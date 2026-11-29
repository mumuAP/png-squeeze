// png-squeeze entry: each screenshot rewritten as the smallest PNG found. Lossless colour-type reduction (palette,
// grey, alpha dropped, tRNS key), row filters screened by zlib, the winner written by an optimal-parsing deflate.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync } from 'node:zlib';
import { decode, ihdr, pngOf } from './png.mjs';
import { formsOf, filtered, chunkBytes, bandSelect, refineRows } from './forms.mjs';
import { deflateOptimal } from './deflate.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const LOG = false;
const SPEED = { depth: 256, iters: 5, stall: 1, minIt: 1, huffLast: 1, granDiv: 160, refine: 16 };
const FINAL_LEVEL = 9;
const DEFLATE_BASE = { longCut: 258, exact: true, hdrScale: 0.7, granDiv: 240, refine: 24, litSeed: false };

function compress(rgba, width, height) {

  const { forms, grey } = formsOf(rgba);
  const cands = [];
  const use = forms.filter((f) => (grey ? f.colourType !== 3 : f.name !== 'pal-lum'));
  for (const f of use) {
    const choices = f.colourType === 3 ? [0, 1, 2, 4, 'brute', 'minsum'] : [0, 1, 2, 3, 4, 'minsum', 'entropy', 'brute'];
    const fulls = choices.map((c) => filtered(f.samples, width, height, f.bpp, c).raw);
    const rs = width * f.bpp + 1;
    const add = (raw, c, est) => {
      const cd = { f, c, raw, est: est + chunkBytes(f) };
      cands.push(cd);
      return cd;
    };
    let bestB = null;
    for (const B of [24, height]) {
      const r = bandSelect(fulls, height, rs, B, 6);
      if (bestB === null || r.total < bestB.total) bestB = { B, total: r.total, raw: r.raw, pick: r.pick };
    }
    let r9 = bestB;
    if (FINAL_LEVEL !== 6) {
      // Only the strategies some band chose at level 6 compete at level 9.
      const used = [...new Set(bestB.pick)].sort((a, b) => a - b);
      if (!used.includes(0)) used.unshift(0);
      const sub = used.map((k) => fulls[k]);
      r9 = bandSelect(sub, height, rs, bestB.B, FINAL_LEVEL);
    }
    // RGBA: rows another filter shrinks a lot (soft shadow edges) are tried with it, by zlib with look-ahead.
    if (f.colourType === 6) refineRows(f.samples, width, height, f.bpp, r9.raw, { ratio: 0.15 });
    add(r9.raw, 'band' + FINAL_LEVEL + '-' + bestB.B, r9.total);
  }
  cands.sort((a, b) => a.est - b.est);
  if (LOG) console.error('  ' + cands.map((c) => `${c.f.name}/${c.c}:${c.est}`).join(' '));
  const top = cands.slice(0, 1);
  let best = null;
  for (const cd of top) {
    const z = deflateOptimal(cd.raw, { ...DEFLATE_BASE, ...SPEED, inits: cd.raw.length > 1500000 ? [1] : [0, 1] });
    const zz = z;
    const size = zz.length + chunkBytes(cd.f);
    if (LOG) console.error(`  ${cd.f.name}/${cd.c} est=${cd.est} opt=${size}`);
    if (best === null || size < best.size) best = { size, f: cd.f, z: zz };
  }
  const chunks = [['IHDR', ihdr(width, height, best.f.colourType)]];
  if (best.f.plte) chunks.push(['PLTE', best.f.plte]);
  if (best.f.trns) chunks.push(['tRNS', best.f.trns]);
  chunks.push(['IDAT', best.z]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

/** A plain fallback: RGBA, Paeth on every row, zlib level 9. */
function safePng(rgba, width, height) {
  const { raw } = filtered(rgba, width, height, 4, 4);
  return pngOf([['IHDR', ihdr(width, height, 6)], ['IDAT', deflateSync(raw, { level: 9, memLevel: 9 })], ['IEND', new Uint8Array(0)]]);
}

/** Whether png decodes to exactly rgba. */
function exact(png, rgba) {
  try {
    const back = decode(png).rgba;
    if (back.length !== rgba.length) return false;
    for (let k = 0; k < rgba.length; k++) if (back[k] !== rgba[k]) return false;
    return true;
  } catch { return false; }
}

for (const id of readdirSync(I).sort()) {
  const src = join(I, id, 'image.png');
  const bytes = new Uint8Array(readFileSync(src));
  mkdirSync(join(O, id), { recursive: true });
  let img;
  try { img = decode(bytes); } catch { writeFileSync(join(O, id, 'image.png'), bytes); continue; }
  let png = null;
  try { png = compress(img.rgba, img.width, img.height); } catch { png = null; }
  if (png === null || !exact(png, img.rgba)) png = safePng(img.rgba, img.width, img.height);
  writeFileSync(join(O, id, 'image.png'), png.length < bytes.length ? png : bytes);
}
