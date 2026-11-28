// The forms an image can be written in losslessly (colour type, palette) and the row filters to try on each.
const BAND_DICT = 32768;
const BRUTE_CTX = 8192;
import { deflateSync } from 'node:zlib';
import { paeth } from './png.mjs';

export function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) { if (counts.size === 256) many = true; else counts.set(c, 1); }
      else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.keys()].sort((a, b) => a - b).map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
  });
  return { opaque, grey, colours };
}

export function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v; else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

export function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

/** Palette entries ordered: transparent first (so tRNS is short), then by `order`. */
export function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  let entries;
  if (Array.isArray(order)) entries = order;
  else entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0, tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { colourType: 3, bpp: 1, samples: indices, plte, trns, entries };
}

export function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  if (type === 1) { for (let x = 0; x < n; x++) out[x] = cur[x] - (x >= bpp ? cur[x - bpp] : 0); return; }
  if (type === 2) { for (let x = 0; x < n; x++) out[x] = cur[x] - (prev ? prev[x] : 0); return; }
  if (type === 3) { for (let x = 0; x < n; x++) out[x] = cur[x] - (((x >= bpp ? cur[x - bpp] : 0) + (prev ? prev[x] : 0)) >> 1); return; }
  for (let x = 0; x < n; x++) {
    const a = x >= bpp ? cur[x - bpp] : 0, b = prev ? prev[x] : 0, c = prev && x >= bpp ? prev[x - bpp] : 0;
    out[x] = cur[x] - paeth(a, b, c);
  }
}

const LOG2 = new Float64Array(65536 + 1);
for (let i = 1; i <= 65536; i++) LOG2[i] = Math.log2(i);

/**
 * Filtered data by `choice`: a filter type for every row, an array of types per row, or a heuristic name:
 * 'minsum', 'entropy', 'pairs', 'brute' (zlib after 32 KiB context at level `bruteLevel`).
 */
export function filtered(samples, width, height, bpp, choice, opt = {}) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, (_, t) => { const r = new Uint8Array(stride + 1); r[0] = t; return r; });
  const seen = new Uint32Array(65536);
  const hist = new Int32Array(256);
  let stamp = 0;
  const types = new Uint8Array(height);
  const ctx = opt.context ?? BRUTE_CTX;
  const lvl = opt.bruteLevel ?? 4;
  const decay = opt.decay ?? 0.98;
  const ghist = new Float64Array(256);
  const hlog = new Float64Array(256);
  {
    let tot = 0;
    for (let v = 0; v < 256; v++) { const sv = v < 128 ? v : 256 - v; ghist[v] = 1000 * Math.pow(2, -sv / 3); tot += ghist[v]; }
    for (let v = 0; v < 256; v++) hlog[v] = Math.log2(tot / (ghist[v] + 0.5));
  }
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    let fixed = typeof choice === 'number' ? choice : Array.isArray(choice) || ArrayBuffer.isView(choice) ? choice[y] : -1;
    if (fixed >= 0) {
      raw[at] = fixed;
      filterRow(fixed, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      types[y] = fixed;
      continue;
    }
    const before = raw.subarray(Math.max(0, at - ctx), at);
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      const row = trial[t].subarray(1);
      filterRow(t, cur, prev, bpp, row);
      let cost;
      if (choice === 'minsum') { cost = 0; for (let x = 0; x < stride; x++) { const v = row[x]; cost += v < 128 ? v : 256 - v; } }
      else if (choice === 'entropy') {
        hist.fill(0);
        for (let x = 0; x < stride; x++) hist[row[x]]++;
        cost = 0;
        for (let v = 0; v < 256; v++) if (hist[v]) cost -= hist[v] * (LOG2[hist[v]] - LOG2[stride]);
      } else if (choice === 'hcost') {
        cost = 0;
        for (let x = 0; x < stride; x++) cost += hlog[row[x]];
      } else if (choice === 'pairs') {
        stamp++; cost = 0;
        for (let x = 1; x < stride; x++) { const p = (row[x - 1] << 8) | row[x]; if (seen[p] !== stamp) { seen[p] = stamp; cost++; } }
      } else {
        cost = deflateSync(trial[t], before.length === 0 ? { level: lvl, memLevel: 9 } : { level: lvl, memLevel: 9, dictionary: before }).length;
      }
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
    types[y] = type;
    if (choice === 'hcost') {
      const r = trial[type];
      for (let x = 1; x <= stride; x++) ghist[r[x]] += 1;
      let tot = 0;
      for (let v = 0; v < 256; v++) { ghist[v] *= decay; tot += ghist[v]; }
      for (let v = 0; v < 256; v++) hlog[v] = Math.log2(tot / (ghist[v] + 0.5));
    }
  }
  return { raw, types };
}

/** The colour forms worth trying. */
export function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    forms.push({ name: 'pal-count', ...paletteForm(rgba, colours, 'count') });
    forms.push({ name: 'pal-lum', ...paletteForm(rgba, colours, 'luminance') });
    if (!grey) return { forms, colours, grey, opaque };
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) { ct = opaque || key !== null ? 0 : 4; if (key !== null) trns = Uint8Array.of(0, key); }
  else { ct = opaque || key !== null ? 2 : 6; if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff); }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ name: 'ct' + ct, colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns });
  return { forms, colours, grey, opaque };
}

export const chunkBytes = (f) => (f.plte ? 12 + f.plte.length : 0) + (f.trns ? 12 + f.trns.length : 0);

/**
 * Band selection: rows in bands of B, each band takes the strategy (among the precomputed full filterings) whose
 * bytes zlib compresses smallest after the 32 KiB already chosen before it.
 */
export function bandSelect(fulls, height, rs, B, level = 9) {
  const raw = new Uint8Array(height * rs);
  const pick = [];
  let total = 0;
  for (let y = 0; y < height; y += B) {
    const e = Math.min(height, y + B);
    const at = y * rs, end = e * rs;
    const dict = raw.subarray(Math.max(0, at - BAND_DICT), at);
    let best = Infinity, bi = 0;
    for (let k = 0; k < fulls.length; k++) {
      const seg = fulls[k].subarray(at, end);
      const c = deflateSync(seg, dict.length ? { level, memLevel: 9, dictionary: dict } : { level, memLevel: 9 }).length;
      if (c < best) { best = c; bi = k; }
    }
    raw.set(fulls[bi].subarray(at, end), at);
    pick.push(bi);
    total += best;
  }
  return { raw, pick, total };
}

/**
 * Row refinement of chosen filtered data raw (in place): a row whose bytes another filter makes much smaller in
 * absolute sum is tried with that filter, judged by zlib over it and the next rows after 32 KiB of context.
 */
export function refineRows(samples, width, height, bpp, raw, opt = {}) {
  const stride = width * bpp, rs = stride + 1;
  const ratio = opt.ratio ?? 0.5, L = opt.look ?? 2, level = opt.level ?? 9;
  const row = new Uint8Array(rs);
  const alt = Array.from({ length: 5 }, () => new Uint8Array(rs));
  const save = new Uint8Array(rs);
  let tried = 0, changed = 0;
  const abs = (r) => { let s = 0; for (let x = 1; x < rs; x++) { const v = r[x]; s += v < 128 ? v : 256 - v; } return s; };
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * rs;
    const ct = raw[at];
    const base = abs(raw.subarray(at, at + rs));
    const cands = [];
    for (let t = 0; t < 5; t++) {
      if (t === ct) continue;
      alt[t][0] = t;
      filterRow(t, cur, prev, bpp, alt[t].subarray(1));
      if (abs(alt[t]) < ratio * base) cands.push(t);
    }
    if (cands.length === 0) continue;
    tried++;
    const end = Math.min(height, y + L) * rs;
    const dict = raw.subarray(Math.max(0, at - 32768), at);
    const z = (seg) => deflateSync(seg, dict.length ? { level, memLevel: 9, dictionary: dict } : { level, memLevel: 9 }).length;
    let best = z(raw.subarray(at, end)), bt = -1;
    save.set(raw.subarray(at, at + rs));
    for (const t of cands) {
      raw.set(alt[t], at);
      const c = z(raw.subarray(at, end));
      if (c < best) { best = c; bt = t; row.set(alt[t]); }
    }
    raw.set(bt >= 0 ? row : save, at);
    if (bt >= 0) changed++;
  }
  return { tried, changed };
}
