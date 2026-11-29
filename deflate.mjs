// An optimal-parsing DEFLATE (RFC 1951) encoder wrapped in zlib (RFC 1950): a binary-tree match finder that keeps every
// position's matches, iterated shortest-path parsing under an adaptive bit-cost model, recursive block splitting and
// length-limited (package-merge) Huffman codes. Pure JavaScript, deterministic: no clock, no randomness.

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

const LEN_SYM = new Uint8Array(259);
for (let s = 0; s < 29; s++) {
  const hi = s === 28 ? 258 : s === 27 ? 257 : LEN_BASE[s + 1] - 1;
  for (let l = LEN_BASE[s]; l <= hi; l++) LEN_SYM[l] = s;
}
LEN_SYM[258] = 28;
const DIST_SYM = new Uint8Array(32769);
for (let s = 0; s < 30; s++) {
  const hi = s === 29 ? 32768 : DIST_BASE[s + 1] - 1;
  for (let d = DIST_BASE[s]; d <= hi; d++) DIST_SYM[d] = s;
}

const WSIZE = 32768;
const WMASK = WSIZE - 1;
const MAXLEN = 258;

/**
 * Every position's matches: for position i, entries off[i]..off[i+1]-1 of len/dist, lengths strictly increasing.
 * A position flagged in `forced` (inside a long match that was skipped) holds one entry to be taken whole or not at all.
 */
export function findMatches(buf, opts = {}) {
  const n = buf.length;
  const depthMax = opts.depth ?? 48;
  const nice = opts.nice ?? 258;
  const skipAt = opts.skipAt ?? 100000;
  const forceMode = opts.forceMode ?? 0;
  const HBITS = 17;
  const HSIZE = 1 << HBITS;
  const head = new Int32Array(HSIZE).fill(-WSIZE - 1);
  const child = new Int32Array(2 * WSIZE);
  let cap = Math.max(1024, n * 2);
  let mlen = new Uint16Array(cap);
  let mdist = new Uint16Array(cap);
  const off = new Int32Array(n + 1);
  const forced = new Uint8Array(n);
  let cnt = 0;
  const push = (l, d) => {
    if (cnt === cap) {
      cap *= 2;
      const a = new Uint16Array(cap); a.set(mlen); mlen = a;
      const b = new Uint16Array(cap); b.set(mdist); mdist = b;
    }
    mlen[cnt] = l; mdist[cnt] = d; cnt++;
  };
  let i = 0;
  let prevLen = 0, prevDist = 0, refPrev = 0, refAt = -2, refFail = -2;
  const runSkip = opts.runSkip ?? 0;
  const runMask = opts.runMask ?? 31;
  const jump = opts.jump ?? 1;
  while (i < n) {
    off[i] = cnt;
    const maxLen = Math.min(MAXLEN, n - i);
    if (maxLen < 3) { i++; continue; }
    const niceLen = Math.min(nice, maxLen);
    if (runSkip && (i & runMask) !== 0 && prevLen === MAXLEN && maxLen === MAXLEN && buf[i + MAXLEN - 1] === buf[i + MAXLEN - 1 - prevDist]) {
      push(MAXLEN, prevDist);
      i++;
      continue;
    }
    const h = (((buf[i] << 16) | (buf[i + 1] << 8) | buf[i + 2]) * 0x9E3779B1) >>> (32 - HBITS);
    let cur = head[h];
    head[h] = i;
    let pLt = 2 * (i & WMASK);
    let pGt = pLt + 1;
    const cutoff = i - WSIZE;
    let bestLen = 2;
    let bestDist = 0;
    if (cur <= cutoff) {
      child[pLt] = -WSIZE - 1; child[pGt] = -WSIZE - 1;
    } else {
      let lenLt = 0, lenGt = 0, len = 0;
      let depth = depthMax;
      for (;;) {
        if (jump && cur === i - prevDist && len < prevLen - 1) len = Math.min(prevLen - 1, maxLen);
        if (len < maxLen && buf[cur + len] === buf[i + len]) {
          len++;
          while (len < maxLen && buf[cur + len] === buf[i + len]) len++;
        }
        {
          if (len === bestLen && len >= 3 && i - cur < bestDist && cnt > off[i]) { bestDist = i - cur; mdist[cnt - 1] = bestDist; }
          if (len > bestLen) {
            bestLen = len; bestDist = i - cur;
            if (cnt > off[i] && DIST_SYM[mdist[cnt - 1]] === DIST_SYM[bestDist]) { mlen[cnt - 1] = len; mdist[cnt - 1] = bestDist; }
            else push(len, bestDist);
            if (len >= niceLen) {
              if (len === MAXLEN && bestDist > 1 && !opts.noRefD) {
                // the previous position's small distance usually still holds: then it is taken as it is
                if (refPrev > 0 && refPrev < bestDist && refAt === i - 1 && i + MAXLEN - 1 < n && buf[i + MAXLEN - 1] === buf[i + MAXLEN - 1 - refPrev]) { bestDist = refPrev; mdist[cnt - 1] = refPrev; }
                else if (refFail !== i - 1) for (let d = 1; d < bestDist && d <= 16; d++) {
                  if (i - d < 0) break;
                  let q = 0;
                  while (q < MAXLEN && buf[i + q] === buf[i + q - d]) q++;
                  if (q === MAXLEN) { bestDist = d; mdist[cnt - 1] = d; break; }
                }
                if (bestDist <= 16) { refPrev = bestDist; refAt = i; } else refFail = i;
              }
              child[pLt] = child[2 * (cur & WMASK)];
              child[pGt] = child[2 * (cur & WMASK) + 1];
              break;
            }
          }
        }
        if (len < maxLen && buf[cur + len] < buf[i + len]) {
          child[pLt] = cur; pLt = 2 * (cur & WMASK) + 1; cur = child[pLt]; lenLt = len; if (lenGt < len) len = lenGt;
        } else {
          child[pGt] = cur; pGt = 2 * (cur & WMASK); cur = child[pGt]; lenGt = len; if (lenLt < len) len = lenLt;
        }
        if (cur <= cutoff || --depth === 0) { child[pLt] = -WSIZE - 1; child[pGt] = -WSIZE - 1; break; }
      }
    }
    prevLen = bestLen; prevDist = bestDist;
    i++;
    if (bestLen >= skipAt) {
      // Inside a long match: each following position keeps only the rest of it, and is not entered in the tree.
      for (let k = 1; k < bestLen && i < n; k++, i++) {
        off[i] = cnt;
        const rest = bestLen - k;
        if (rest >= 3) { push(rest, bestDist); forced[i] = forceMode; }
      }
    }
  }
  off[n] = cnt;
  return { off, len: mlen, dist: mdist, forced, n };
}

/** Cost model: bits per literal/length symbol and per distance symbol, from frequencies (entropy), or a default. */
function costsFromFreqs(lf, df) {
  const lc = new Float64Array(286);
  const dc = new Float64Array(30);
  let lt = 0, dt = 0;
  for (let s = 0; s < 286; s++) lt += lf[s];
  for (let s = 0; s < 30; s++) dt += df[s];
  const llog = Math.log2(lt || 1), dlog = Math.log2(dt || 1);
  for (let s = 0; s < 286; s++) lc[s] = lf[s] ? llog - Math.log2(lf[s]) : llog + 1;
  for (let s = 0; s < 30; s++) dc[s] = df[s] ? dlog - Math.log2(df[s]) : dlog + 1;
  return { lc, dc };
}

function defaultCosts() {
  const lc = new Float64Array(286);
  const dc = new Float64Array(30);
  for (let s = 0; s < 144; s++) lc[s] = 8;
  for (let s = 144; s < 256; s++) lc[s] = 9;
  for (let s = 256; s < 280; s++) lc[s] = 7;
  for (let s = 280; s < 286; s++) lc[s] = 8;
  for (let s = 0; s < 30; s++) dc[s] = 5;
  return { lc, dc };
}

/**
 * Shortest path over [start, end) under costs {lc, dc}: fills choiceLen/choiceDist (0 = literal) for the range and
 * returns the symbol stream as parallel arrays {lens, dists, count} (len 0 = literal byte in dists slot... see below).
 */
function parse(buf, M, start, end, costs, work) {
  const longCut = work.longCut;
  const lenCap = work.lenCap;
  const { off, len: mlen, dist: mdist, forced } = M;
  const { lc, dc } = costs;
  const cost = work.cost;
  const cl = work.cl;
  const cd = work.cd;
  const lenCost = work.lenCost;
  for (let l = 3; l <= 258; l++) { const s = LEN_SYM[l]; lenCost[l] = lc[257 + s] + LEN_EXTRA[s]; }
  const distCost = work.distCost;
  for (let s = 0; s < 30; s++) distCost[s] = dc[s] + DIST_EXTRA[s];
  const span = end - start;
  cost[span] = 0;
  for (let i = end - 1; i >= start; i--) {
    const r = i - start;
    let best = lc[buf[i]] + cost[r + 1];
    let bl = 0, bd = 0;
    const a = off[i], b = off[i + 1];
    if (a < b) {
      const lim = end - i;
      if (forced[i]) {
        let l = mlen[a];
        if (l > lim) l = lim;
        if (l >= 3) {
          const d = mdist[a];
          const c = lenCost[l] + distCost[d <= 32768 ? DIST_SYM[d] : 29] + cost[r + l];
          if (c < best) { best = c; bl = l; bd = d; }
        }
      } else {
        let prev = 2;
        for (let k = a; k < b; k++) {
          let ml = mlen[k];
          const d = mdist[k];
          const dcost = distCost[DIST_SYM[d]];
          if (ml > lim) ml = lim;
          let l0 = prev + 1;
          if (ml >= longCut && k === b - 1) l0 = ml;
          let l1 = ml;
          if (ml - l0 > lenCap) {
            l1 = l0 + lenCap;
            const c = lenCost[ml] + dcost + cost[r + ml];
            if (c < best) { best = c; bl = ml; bd = d; }
          }
          for (let l = l0; l <= l1; l++) {
            const c = lenCost[l] + dcost + cost[r + l];
            if (c < best) { best = c; bl = l; bd = d; }
          }
          if (ml > prev) prev = ml;
          if (ml === lim) break;
        }
      }
    }
    cost[r] = best;
    cl[r] = bl;
    cd[r] = bd;
  }
  // Walk forward into the symbol stream.
  const lens = work.lens, dists = work.dists;
  let c = 0;
  for (let r = 0; r < span; ) {
    const l = cl[r];
    if (l === 0) { lens[c] = 0; dists[c] = buf[start + r]; c++; r++; }
    else { lens[c] = l; dists[c] = cd[r]; c++; r += l; }
  }
  return c;
}

/** Symbol frequencies of a stream segment. */
function freqsOf(lens, dists, a, b, lf, df) {
  lf.fill(0); df.fill(0);
  for (let k = a; k < b; k++) {
    const l = lens[k];
    if (l === 0) lf[dists[k]]++;
    else { lf[257 + LEN_SYM[l]]++; df[DIST_SYM[dists[k]]]++; }
  }
  lf[256] = 1;
}

const FH_W = new Float64Array(1024), FH_P = new Int32Array(1024), FH_S = new Int32Array(300), FH_D = new Int32Array(1024);
/** Huffman code lengths by the two-queue method; package-merge when a length passes maxBits. */
const FH_K = new Float64Array(300);
export function fastLengths(freqs, n, maxBits, out, approx = false) {
  out.fill(0);
  let m = 0;
  for (let s = 0; s < n; s++) if (freqs[s] > 0) FH_K[m++] = freqs[s] * 512 + s;
  if (m === 0) return out;
  if (m === 1) { out[FH_K[0] % 512] = 1; return out; }
  const keys = FH_K.subarray(0, m);
  keys.sort();
  for (let k = 0; k < m; k++) { const s = keys[k] % 512; FH_S[k] = s; FH_W[k] = freqs[s]; }
  let li = 0, qi = m, qn = m;
  while (qn < 2 * m - 1) {
    let a, b;
    if (li < m && (qi >= qn || FH_W[li] <= FH_W[qi])) a = li++; else a = qi++;
    if (li < m && (qi >= qn || FH_W[li] <= FH_W[qi])) b = li++; else b = qi++;
    FH_W[qn] = FH_W[a] + FH_W[b]; FH_P[a] = qn; FH_P[b] = qn; qn++;
  }
  FH_D[qn - 1] = 0;
  for (let k = qn - 2; k >= 0; k--) FH_D[k] = FH_D[FH_P[k]] + 1;
  let over = false;
  for (let k = 0; k < m; k++) if (FH_D[k] > maxBits) { over = true; break; }
  if (over) {
    if (!approx) return codeLengths(freqs, n, maxBits, out);
    // Clamp, then lengthen the deepest codes below the limit until the Kraft sum fits.
    let kraft = 0;
    const full = 2 ** maxBits;
    for (let k = 0; k < m; k++) { if (FH_D[k] > maxBits) FH_D[k] = maxBits; kraft += 2 ** (maxBits - FH_D[k]); }
    while (kraft > full) {
      let j = 0;
      while (FH_D[j] >= maxBits) j++;
      let L = FH_D[j];
      // the leaf of greatest depth below the limit (leaves ascend by weight, so depths do not rise)
      kraft -= 2 ** (maxBits - L - 1);
      FH_D[j] = L + 1;
    }
  }
  for (let k = 0; k < m; k++) out[FH_S[k]] = FH_D[k];
  return out;
}

const HB_ALL = new Uint8Array(316), HB_CF = new Int32Array(19), HB_CL = new Uint8Array(19);
/** Header bits with every run code allowed (an estimate: the writer tries all eight variants). */
function headerBitsFast(ll, dl) {
  let hlit = 286; while (hlit > 257 && ll[hlit - 1] === 0) hlit--;
  let hdist = 30; while (hdist > 1 && dl[hdist - 1] === 0) hdist--;
  const total = hlit + hdist;
  HB_ALL.set(ll.subarray(0, hlit), 0); HB_ALL.set(dl.subarray(0, hdist), hlit);
  HB_CF.fill(0);
  let extra = 0, i = 0;
  while (i < total) {
    const v = HB_ALL[i];
    let run = 1;
    while (i + run < total && HB_ALL[i + run] === v) run++;
    i += run;
    if (v === 0) {
      while (run >= 11) { const k = Math.min(run, 138); HB_CF[18]++; extra += 7; run -= k; }
      if (run >= 3) { HB_CF[17]++; extra += 3; run = 0; }
    } else if (run >= 4) {
      HB_CF[v]++; run--;
      while (run >= 3) { const k = Math.min(run, 6); HB_CF[16]++; extra += 2; run -= k; }
    }
    HB_CF[v] += run;
  }
  fastLengths(HB_CF, 19, 7, HB_CL);
  let hclen = 19; while (hclen > 4 && HB_CL[CL_ORDER[hclen - 1]] === 0) hclen--;
  let bits = 14 + 3 * hclen + extra;
  for (let s = 0; s < 19; s++) bits += HB_CF[s] * HB_CL[s];
  return bits;
}

/** Length-limited Huffman code lengths by package-merge. */
export function codeLengths(freqs, n, maxBits, out = new Uint8Array(n)) {
  out.fill(0);
  const syms = [];
  for (let s = 0; s < n; s++) if (freqs[s] > 0) syms.push(s);
  if (syms.length === 0) return out;
  if (syms.length === 1) { out[syms[0]] = 1; return out; }
  syms.sort((x, y) => freqs[x] - freqs[y] || x - y);
  const m = syms.length;
  const leafW = syms.map((s) => freqs[s]);
  // levels[l] = { w: [], a: [], b: [] } where a = -1-leafIndex for leaf, or child indices into levels[l-1]
  const levels = [];
  let prevW = leafW.slice();
  let prevA = leafW.map((_, k) => -1 - k);
  let prevB = leafW.map(() => 0);
  levels.push({ w: prevW, a: prevA, b: prevB });
  for (let l = 1; l < maxBits; l++) {
    const w = [], A = [], B = [];
    let li = 0, pi = 0;
    const np = prevW.length >> 1;
    while (li < m || pi < np) {
      const pw = pi < np ? prevW[2 * pi] + prevW[2 * pi + 1] : Infinity;
      if (li < m && leafW[li] <= pw) { w.push(leafW[li]); A.push(-1 - li); B.push(0); li++; }
      else { w.push(pw); A.push(2 * pi); B.push(2 * pi + 1); pi++; }
    }
    levels.push({ w, a: A, b: B });
    prevW = w;
  }
  const cnt = new Int32Array(m);
  const take = 2 * m - 2;
  // iterative count
  const stackL = [], stackI = [];
  const top = levels.length - 1;
  for (let k = 0; k < take; k++) { stackL.push(top); stackI.push(k); }
  while (stackL.length) {
    const l = stackL.pop(), k = stackI.pop();
    const a = levels[l].a[k];
    if (a < 0) cnt[-1 - a]++;
    else { stackL.push(l - 1); stackI.push(a); stackL.push(l - 1); stackI.push(levels[l].b[k]); }
  }
  for (let k = 0; k < m; k++) out[syms[k]] = cnt[k];
  return out;
}

/** Canonical codes (bit-reversed for LSB-first writing) from lengths. */
function canonical(lengths, n) {
  const blCount = new Int32Array(16);
  for (let s = 0; s < n; s++) blCount[lengths[s]]++;
  blCount[0] = 0;
  const next = new Int32Array(16);
  let code = 0;
  for (let b = 1; b < 16; b++) { code = (code + blCount[b - 1]) << 1; next[b] = code; }
  const codes = new Int32Array(n);
  for (let s = 0; s < n; s++) {
    const L = lengths[s];
    if (L) {
      let c = next[L]++, r = 0;
      for (let k = 0; k < L; k++) { r = (r << 1) | (c & 1); c >>= 1; }
      codes[s] = r;
    }
  }
  return codes;
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/** The run-length coded code-length sequence for the header, by option flags (use16, use17, use18). */
function rleLengths(all, total, use16, use17, use18) {
  const out = []; // pairs [sym, extra]
  let i = 0;
  while (i < total) {
    const v = all[i];
    let run = 1;
    while (i + run < total && all[i + run] === v) run++;
    i += run;
    if (v === 0 && (use17 || use18)) {
      while (run >= 3) {
        if (use18 && run >= 11) { const k = Math.min(run, 138); out.push(18, k - 11); run -= k; }
        else if (use17) { const k = Math.min(run, 10); out.push(17, k - 3); run -= k; }
        else break;
      }
    } else if (use16 && run >= 4) {
      out.push(v, 0); run--;
      while (run >= 3) { const k = Math.min(run, 6); out.push(16, k - 3); run -= k; }
    }
    while (run > 0) { out.push(v, 0); run--; }
  }
  return out;
}

/** The best header for lit/len lengths ll and distance lengths dl: {bits, write(w)}. */
function headerOf(ll, dl, fast = false) {
  let hlit = 286; while (hlit > 257 && ll[hlit - 1] === 0) hlit--;
  let hdist = 30; while (hdist > 1 && dl[hdist - 1] === 0) hdist--;
  const all = new Uint8Array(hlit + hdist);
  all.set(ll.subarray(0, hlit), 0);
  all.set(dl.subarray(0, hdist), hlit);
  let best = null;
  for (let opt = fast ? 7 : 0; opt < 8; opt++) {
    const rle = rleLengths(all, hlit + hdist, opt & 1, opt & 2, opt & 4);
    const cf = new Int32Array(19);
    for (let k = 0; k < rle.length; k += 2) cf[rle[k]]++;
    const clen = fastLengths(cf, 19, 7, new Uint8Array(19));
    let hclen = 19; while (hclen > 4 && clen[CL_ORDER[hclen - 1]] === 0) hclen--;
    let bits = 14 + 3 * hclen;
    for (let k = 0; k < rle.length; k += 2) {
      const s = rle[k];
      bits += clen[s] + (s === 16 ? 2 : s === 17 ? 3 : s === 18 ? 7 : 0);
    }
    if (best === null || bits < best.bits) best = { bits, rle, clen, hclen, hlit, hdist };
  }
  return best;
}

/** Bits of a dynamic block for a stream segment (header + data), with its lengths. */
function blockCost(lens, dists, a, b, lf, df, ll, dl) {
  freqsOf(lens, dists, a, b, lf, df);
  fastLengths(lf, 286, 15, ll);
  fastLengths(df, 30, 15, dl);
  let hasD = false; for (let s = 0; s < 30; s++) if (dl[s]) { hasD = true; break; }
  if (!hasD) dl[0] = 1;
  let bits = 3;
  for (let s = 0; s < 286; s++) bits += lf[s] * (ll[s] + (s >= 257 ? LEN_EXTRA[s - 257] : 0));
  for (let s = 0; s < 30; s++) bits += df[s] * (dl[s] + DIST_EXTRA[s]);
  bits += headerOf(ll, dl).bits;
  return bits;
}

class BitWriter {
  constructor(cap) { this.buf = new Uint8Array(cap); this.pos = 0; this.acc = 0; this.n = 0; }
  bits(v, n) {
    this.acc |= v << this.n; this.n += n;
    while (this.n >= 8) {
      if (this.pos === this.buf.length) { const b = new Uint8Array(this.buf.length * 2); b.set(this.buf); this.buf = b; }
      this.buf[this.pos++] = this.acc & 255; this.acc >>>= 8; this.n -= 8;
    }
  }
  flush() { if (this.n > 0) this.bits(0, 8 - this.n); return this.buf.subarray(0, this.pos); }
}

function writeBlock(w, lens, dists, a, b, final) {
  const lf = new Float64Array(286), df = new Float64Array(30);
  freqsOf(lens, dists, a, b, lf, df);
  const ll = codeLengths(lf, 286, 15);
  const dl = codeLengths(df, 30, 15);
  let hasD = false; for (let s = 0; s < 30; s++) if (dl[s]) { hasD = true; break; }
  if (!hasD) dl[0] = 1;
  const h = headerOf(ll, dl);
  w.bits(final ? 1 : 0, 1); w.bits(2, 2);
  w.bits(h.hlit - 257, 5); w.bits(h.hdist - 1, 5); w.bits(h.hclen - 4, 4);
  for (let k = 0; k < h.hclen; k++) w.bits(h.clen[CL_ORDER[k]], 3);
  const ccodes = canonical(h.clen, 19);
  for (let k = 0; k < h.rle.length; k += 2) {
    const s = h.rle[k];
    w.bits(ccodes[s], h.clen[s]);
    if (s === 16) w.bits(h.rle[k + 1], 2); else if (s === 17) w.bits(h.rle[k + 1], 3); else if (s === 18) w.bits(h.rle[k + 1], 7);
  }
  const lcode = canonical(ll, 286), dcode = canonical(dl, 30);
  for (let k = a; k < b; k++) {
    const l = lens[k];
    if (l === 0) { const v = dists[k]; w.bits(lcode[v], ll[v]); }
    else {
      const s = LEN_SYM[l];
      w.bits(lcode[257 + s], ll[257 + s]);
      if (LEN_EXTRA[s]) w.bits(l - LEN_BASE[s], LEN_EXTRA[s]);
      const d = dists[k], ds = DIST_SYM[d];
      w.bits(dcode[ds], dl[ds]);
      if (DIST_EXTRA[ds]) w.bits(d - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  w.bits(lcode[256], ll[256]);
}

function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length; ) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

/** Find a split of stream segment [a, b) by sampling (zopfli's search): returns {k, cost} or null. */
function bestSplit(lens, dists, a, b, scratch) {
  const { lf, df, ll, dl } = scratch;
  const f = (k) => blockCost(lens, dists, a, k, lf, df, ll, dl) + blockCost(lens, dists, k, b, lf, df, ll, dl);
  let lo = a + 1, hi = b;
  if (hi - lo < 16) return null;
  let bestK = -1, bestC = Infinity;
  const NS = 9;
  while (hi - lo > 8) {
    const step = (hi - lo) / (NS + 1);
    let localK = -1, localC = Infinity, li = 0;
    for (let s = 1; s <= NS; s++) {
      const k = Math.floor(lo + s * step);
      const c = f(k);
      if (c < localC) { localC = c; localK = k; li = s; }
    }
    if (localC < bestC) { bestC = localC; bestK = localK; }
    const nlo = Math.floor(lo + (li - 1) * step), nhi = Math.floor(lo + (li + 1) * step);
    if (nhi - nlo >= hi - lo) break;
    lo = Math.max(a + 1, nlo); hi = Math.min(b, nhi);
  }
  return bestK < 0 ? null : { k: bestK, cost: bestC };
}

/** Split points (stream indices) of [0, count) by recursive best splits, at most maxBlocks blocks. */
function splitStream(lens, dists, count, maxBlocks, scratch) {
  const { lf, df, ll, dl } = scratch;
  let blocks = [{ a: 0, b: count, cost: blockCost(lens, dists, 0, count, lf, df, ll, dl), done: false }];
  while (blocks.length < maxBlocks) {
    let pick = -1, big = -1;
    for (let k = 0; k < blocks.length; k++) if (!blocks[k].done && blocks[k].b - blocks[k].a > big) { big = blocks[k].b - blocks[k].a; pick = k; }
    if (pick < 0) break;
    const blk = blocks[pick];
    const s = bestSplit(lens, dists, blk.a, blk.b, scratch);
    if (s === null || s.cost >= blk.cost - 64) { blk.done = true; continue; }
    const left = { a: blk.a, b: s.k, cost: blockCost(lens, dists, blk.a, s.k, lf, df, ll, dl), done: false };
    const right = { a: s.k, b: blk.b, cost: blockCost(lens, dists, s.k, blk.b, lf, df, ll, dl), done: false };
    blocks.splice(pick, 1, left, right);
  }
  return blocks;
}


/**
 * Optimal segmentation of the stream [0, count) at granule boundaries (every `gran` input bytes) by dynamic
 * programming over an entropy estimate of each segment's dynamic-block cost. Returns blocks [{a, b}] in stream indices.
 */
function splitDP(lens, dists, count, granC, maxSegG, exact = false, R = 1, splitTries = 0, hdrScale = 1) {
  // boundaries: stream indices where input position crosses multiples of gran (fine granules, R to a coarse one)
  const gran = Math.max(1, Math.floor(granC / R));
  const bIdx = [0];
  let pos = 0, next = gran;
  for (let k = 0; k < count; k++) {
    pos += lens[k] === 0 ? 1 : lens[k];
    if (pos >= next && k + 1 < count) { bIdx.push(k + 1); while (next <= pos) next += gran; }
  }
  bIdx.push(count);
  const m = bIdx.length - 1;
  const NS = 316;
  const pref = new Float64Array((m + 1) * NS);
  const prefX = new Float64Array(m + 1);
  const cur = new Float64Array(NS);
  let extra = 0;
  for (let g = 0; g < m; g++) {
    for (let k = bIdx[g]; k < bIdx[g + 1]; k++) {
      const l = lens[k];
      if (l === 0) cur[dists[k]]++;
      else {
        const s = LEN_SYM[l]; cur[257 + s]++; extra += LEN_EXTRA[s];
        const ds = DIST_SYM[dists[k]]; cur[286 + ds]++; extra += DIST_EXTRA[ds];
      }
    }
    pref.set(cur, (g + 1) * NS);
    prefX[g + 1] = extra;
  }
  const LG = (x) => (x > 0 ? x * Math.log2(x) : 0);
  const segCost = (a, b) => {
    const A = a * NS, B = b * NS;
    let tl = 1, td = 0, sl = 0, sd = 0, used = 1;
    for (let s = 0; s < 286; s++) { const c = pref[B + s] - pref[A + s]; if (c > 0) { tl += c; sl += LG(c); used++; } }
    for (let s = 286; s < NS; s++) { const c = pref[B + s] - pref[A + s]; if (c > 0) { td += c; sd += LG(c); used++; } }
    const bits = LG(tl) - sl + (td > 0 ? LG(td) - sd : 0) + (prefX[b] - prefX[a]);
    return bits + 3 + 60 + used * 4.2;
  };
  const xlf = new Float64Array(286), xdf = new Float64Array(30), xll = new Uint8Array(286), xdl = new Uint8Array(30);
  const segExact = (a, b) => {
    const A = a * NS, B = b * NS;
    for (let s = 0; s < 286; s++) xlf[s] = pref[B + s] - pref[A + s];
    for (let s = 0; s < 30; s++) xdf[s] = pref[B + 286 + s] - pref[A + 286 + s];
    xlf[256] = 1;
    fastLengths(xlf, 286, 15, xll, true);
    fastLengths(xdf, 30, 15, xdl, true);
    let hasD = false; for (let s = 0; s < 30; s++) if (xdl[s]) { hasD = true; break; }
    if (!hasD) xdl[0] = 1;
    let bits = 3 + (prefX[b] - prefX[a]);
    for (let s = 0; s < 286; s++) bits += xlf[s] * xll[s];
    for (let s = 0; s < 30; s++) bits += xdf[s] * xdl[s];
    return bits + hdrScale * headerBitsFast(xll, xdl);
  };
  const cost = exact ? segExact : segCost;
  // DP over the coarse boundaries (every R-th fine one, and the end).
  const co = [];
  for (let g = 0; g < m; g += R) co.push(g);
  co.push(m);
  const mc = co.length - 1;
  const best = new Float64Array(mc + 1).fill(Infinity);
  const from = new Int32Array(mc + 1);
  best[0] = 0;
  for (let b = 1; b <= mc; b++) {
    for (let a = Math.max(0, b - maxSegG); a < b; a++) {
      const c = best[a] + cost(co[a], co[b]);
      if (c < best[b]) { best[b] = c; from[b] = a; }
    }
  }
  let cuts = [];
  for (let b = mc; b > 0; b = from[b]) cuts.push(co[b]);
  cuts.reverse();
  if (R > 1) {
    // Move each cut to its best fine boundary nearby, or drop it.
    for (let pass = 0; pass < 2; pass++) {
      let moved = false;
      for (let j = 0; j < cuts.length - 1; j++) {
        const p = j === 0 ? 0 : cuts[j - 1], c0 = cuts[j], q = cuts[j + 1];
        let bc = cost(p, c0) + cost(c0, q), bt = c0;
        const lo = Math.max(p + 1, c0 - R), hi = Math.min(q - 1, c0 + R);
        for (let t = lo; t <= hi; t++) {
          if (t === c0) continue;
          const c = cost(p, t) + cost(t, q);
          if (c < bc) { bc = c; bt = t; }
        }
        const whole = cost(p, q);
        if (whole <= bc) { cuts.splice(j, 1); j--; moved = true; continue; }
        if (bt !== c0) { cuts[j] = bt; moved = true; }
      }
      if (!moved) break;
    }
    // Greedy: cut a block in two where that saves the most.
    for (let pass = 0; pass < splitTries; pass++) {
      let added = false;
      const out = [];
      let p = 0;
      for (const q of cuts) {
        const whole = cost(p, q);
        let bc = whole, bt = -1;
        for (let t = p + 1; t < q; t++) {
          const c = cost(p, t) + cost(t, q);
          if (c < bc) { bc = c; bt = t; }
        }
        if (bt >= 0 && bc < whole - 8) { out.push(bt); added = true; }
        out.push(q);
        p = q;
      }
      cuts = out;
      if (!added) break;
    }
  }
  const blocks = [];
  let prev = 0;
  for (const b of cuts) { blocks.push({ a: bIdx[prev], b: bIdx[b] }); prev = b; }
  return blocks;
}

/**
 * zlib stream of buf, smallest the search finds. opts: depth, nice, iters (cost-model passes per block),
 * maxBlocks, M (precomputed matches).
 */
export function deflateOptimal(buf, opts = {}) {
  const n = buf.length;
  const M = opts.M ?? findMatches(buf, opts);
  const iters = opts.iters ?? 6;
  const maxBlocks = opts.maxBlocks ?? 24;
  const work = {
    cost: new Float64Array(n + 1), cl: new Uint16Array(n + 1), cd: new Uint16Array(n + 1),
    lenCost: new Float64Array(259), distCost: new Float64Array(30),
    lens: new Uint16Array(n + 1), dists: new Uint16Array(n + 1), longCut: opts.longCut ?? 999, lenCap: opts.lenCap ?? 999,
  };
  const scratch = { lf: new Float64Array(286), df: new Float64Array(30), ll: new Uint8Array(286), dl: new Uint8Array(30) };
  // Global passes to find a stream to split.
  // Global passes from two starting models (fixed-Huffman-like, and literal statistics), the better kept.
  let costs = null, count = 0, bestG = Infinity;
  const inits = opts.inits ?? [0, 1];
  const gp = opts.globalIters ?? 2;
  let keepL = null, keepD = null;
  for (const mode of inits) {
    let c;
    if (mode === 1) {
      const lf = new Float64Array(286), df = new Float64Array(30);
      for (let i = 0; i < n; i++) lf[buf[i]]++;
      for (let s = 257; s < 286; s++) lf[s] = n / 64;
      for (let s = 0; s < 30; s++) df[s] = 1;
      c = costsFromFreqs(lf, df);
    } else c = defaultCosts();
    let cnt = 0;
    for (let it = 0; it < gp; it++) {
      cnt = parse(buf, M, 0, n, c, work);
      freqsOf(work.lens, work.dists, 0, cnt, scratch.lf, scratch.df);
      c = costsFromFreqs(scratch.lf, scratch.df);
    }
    const bits = blockCost(work.lens, work.dists, 0, cnt, scratch.lf, scratch.df, scratch.ll, scratch.dl);
    if (opts.trace) console.log('  init', mode, (bits / 8) | 0);
    if (bits < bestG) {
      bestG = bits; costs = c; count = cnt;
      if (inits.length > 1) { keepL = work.lens.slice(0, cnt); keepD = work.dists.slice(0, cnt); }
    }
  }
  if (keepL !== null) { work.lens.set(keepL); work.dists.set(keepD); }
  const blocks = (opts.split ?? 'dp') === 'dp'
    ? splitDP(work.lens, work.dists, count, opts.gran ?? Math.max(4096, Math.ceil(n / (opts.granDiv ?? 160))), opts.maxSegG ?? 200, opts.exact ?? false, opts.refine ?? 1, opts.splitTries ?? 0, opts.hdrScale ?? 1)
    : splitStream(work.lens, work.dists, count, maxBlocks, scratch);
  if (opts.trace) console.log('  blocks', blocks.length);
  // Byte ranges of the blocks.
  const ranges = [];
  {
    let pos = 0, k = 0;
    for (const blk of blocks) {
      const a = pos;
      for (; k < blk.b; k++) pos += work.lens[k] === 0 ? 1 : work.lens[k];
      ranges.push([a, pos]);
    }
  }
  const outLens = new Uint16Array(n + 1), outDists = new Uint16Array(n + 1);
  let outCount = 0;
  const marks = [];
  const maxIt = opts.iters ?? 8;
  const stallMax = opts.stall ?? 3, minIt = opts.minIt ?? 4;
  const keep = (cnt, bits, st) => {
    if (bits < st.bits) { st.bits = bits; st.L = work.lens.slice(0, cnt); st.D = work.dists.slice(0, cnt); st.N = cnt; }
  };
  const blend = opts.blend ?? 0;
  const pl = new Float64Array(286), pd = new Float64Array(30);
  for (const [a, b] of ranges) {
    const st = { bits: Infinity, L: null, D: null, N: 0 };
    // Two seeds, one pass each: the global model, and a literal-leaning model from the block's byte histogram.
    let cnt = parse(buf, M, a, b, costs, work);
    let bits = blockCost(work.lens, work.dists, 0, cnt, scratch.lf, scratch.df, scratch.ll, scratch.dl);
    keep(cnt, bits, st);
    let cG = costsFromFreqs(scratch.lf, scratch.df), bG = bits;
    if (opts.litSeed ?? true) {
      const lf = new Float64Array(286), df = new Float64Array(30);
      for (let i = a; i < b; i++) lf[buf[i]]++;
      for (let s = 257; s < 286; s++) lf[s] = (b - a) / 4096;
      for (let s = 0; s < 30; s++) df[s] = 1;
      cnt = parse(buf, M, a, b, costsFromFreqs(lf, df), work);
      bits = blockCost(work.lens, work.dists, 0, cnt, scratch.lf, scratch.df, scratch.ll, scratch.dl);
      keep(cnt, bits, st);
    } else bits = Infinity;
    let c = bits < bG ? costsFromFreqs(scratch.lf, scratch.df) : cG;
    let last = Math.min(bits, bG), stall = 0;
    for (let it = 0; it < maxIt; it++) {
      cnt = parse(buf, M, a, b, c, work);
      bits = blockCost(work.lens, work.dists, 0, cnt, scratch.lf, scratch.df, scratch.ll, scratch.dl);
      if (opts.trace) console.log('  blk', a, it, (bits / 8) | 0);
      keep(cnt, bits, st);
      if (blend > 0 && it > 0) {
        for (let s = 0; s < 286; s++) { const v = scratch.lf[s]; scratch.lf[s] = v + blend * (pl[s] - v); pl[s] = v; }
        for (let s = 0; s < 30; s++) { const v = scratch.df[s]; scratch.df[s] = v + blend * (pd[s] - v); pd[s] = v; }
      } else if (blend > 0) { pl.set(scratch.lf); pd.set(scratch.df); }
      c = costsFromFreqs(scratch.lf, scratch.df);
      if (bits >= last * (1 - 0.0005)) { if (++stall >= stallMax && it >= minIt) break; } else stall = 0;
      last = bits;
    }
    for (let h = 0; h < (opts.huffLast ?? 0); h++) {
      // A pass priced by the best stream's own code lengths (unused symbols at 15 bits).
      blockCost(st.L, st.D, 0, st.N, scratch.lf, scratch.df, scratch.ll, scratch.dl);
      const lc = new Float64Array(286), dc = new Float64Array(30);
      for (let s = 0; s < 286; s++) lc[s] = scratch.ll[s] || 15;
      for (let s = 0; s < 30; s++) dc[s] = scratch.dl[s] || 15;
      const cnt = parse(buf, M, a, b, { lc, dc }, work);
      const bits = blockCost(work.lens, work.dists, 0, cnt, scratch.lf, scratch.df, scratch.ll, scratch.dl);
      keep(cnt, bits, st);
    }
    outLens.set(st.L, outCount); outDists.set(st.D, outCount);
    marks.push([outCount, outCount + st.N]);
    outCount += st.N;
  }
  for (let round = 1; round < (opts.rounds ?? 1); round++) {
    const L0 = outLens.slice(0, outCount), D0 = outDists.slice(0, outCount);
    const blks = splitDP(L0, D0, outCount, opts.gran2 ?? opts.gran ?? Math.max(4096, Math.ceil(n / 160)), opts.maxSegG2 ?? opts.maxSegG ?? 200, opts.exact ?? false, opts.refine ?? 1, opts.splitTries ?? 0, opts.hdrScale ?? 1);
    let pos = 0, k = 0, nc = 0;
    marks.length = 0;
    for (const blk of blks) {
      const a = pos;
      for (; k < blk.b; k++) pos += L0[k] === 0 ? 1 : L0[k];
      const b = pos;
      const st = { bits: Infinity, L: null, D: null, N: 0 };
      // seed: the previous round's own symbols over this range
      freqsOf(L0, D0, blk.a, blk.b, scratch.lf, scratch.df);
      st.bits = blockCost(L0, D0, blk.a, blk.b, scratch.lf, scratch.df, scratch.ll, scratch.dl);
      st.L = L0.slice(blk.a, blk.b); st.D = D0.slice(blk.a, blk.b); st.N = blk.b - blk.a;
      let c = costsFromFreqs(scratch.lf, scratch.df), last = st.bits, stall = 0;
      for (let it = 0; it < (opts.iters2 ?? 4); it++) {
        const cnt = parse(buf, M, a, b, c, work);
        const bits = blockCost(work.lens, work.dists, 0, cnt, scratch.lf, scratch.df, scratch.ll, scratch.dl);
        keep(cnt, bits, st);
        c = costsFromFreqs(scratch.lf, scratch.df);
        if (bits >= last * (1 - 0.0005)) { if (++stall >= 2) break; } else stall = 0;
        last = bits;
      }
      outLens.set(st.L, nc); outDists.set(st.D, nc);
      marks.push([nc, nc + st.N]);
      nc += st.N;
    }
    outCount = nc;
  }
  if (opts.expose) opts.expose.stream = { lens: outLens, dists: outDists, count: outCount, marks };
  const w = new BitWriter(Math.max(1024, n >> 2));
  w.bits(0x78, 8); w.bits(0xda, 8);
  marks.forEach(([a, b], k) => writeBlock(w, outLens, outDists, a, b, k === marks.length - 1));
  const body = w.flush();
  const out = new Uint8Array(body.length + 4);
  out.set(body);
  const ad = adler32(buf);
  out[body.length] = ad >>> 24; out[body.length + 1] = (ad >>> 16) & 255; out[body.length + 2] = (ad >>> 8) & 255; out[body.length + 3] = ad & 255;
  return out;
}
