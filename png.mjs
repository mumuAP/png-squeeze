// PNG reading (any 8-bit non-interlaced PNG to RGBA) and writing (chunks with CRC).
import { inflateSync } from 'node:zlib';

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

export function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

export function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}

/** RGBA of a PNG (8-bit, non-interlaced). */
export function decode(bytes) {
  const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, width = 0, height = 0, ct = 0;
  let plte = null, trns = null;
  const idat = [];
  while (at < bytes.length) {
    const len = dv.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') { width = dv.getUint32(at + 8); height = dv.getUint32(at + 12); ct = bytes[at + 17]; if (bytes[at + 16] !== 8 || bytes[at + 20] !== 0) throw new Error('unsupported PNG'); }
    else if (type === 'PLTE') plte = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
    at += 12 + len;
  }
  const raw = inflateSync(Buffer.concat(idat));
  const ch = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[ct];
  const stride = width * ch;
  const px = new Uint8Array(stride * height);
  for (let y = 0; y < height; y++) {
    const f = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1, dst = y * stride;
    for (let x = 0; x < stride; x++) {
      const a = x >= ch ? px[dst + x - ch] : 0;
      const b = y > 0 ? px[dst + x - stride] : 0;
      const c = x >= ch && y > 0 ? px[dst + x - stride - ch] : 0;
      let v = raw[src + x];
      if (f === 1) v += a; else if (f === 2) v += b; else if (f === 3) v += (a + b) >> 1; else if (f === 4) v += paeth(a, b, c);
      px[dst + x] = v;
    }
  }
  const rgba = new Uint8Array(width * height * 4);
  for (let i = 0; i < width * height; i++) {
    let r, g, b, a = 255;
    if (ct === 6) { r = px[4 * i]; g = px[4 * i + 1]; b = px[4 * i + 2]; a = px[4 * i + 3]; }
    else if (ct === 2) { r = px[3 * i]; g = px[3 * i + 1]; b = px[3 * i + 2]; if (trns && ((trns[1] === r && trns[3] === g && trns[5] === b))) a = 0; }
    else if (ct === 0) { r = g = b = px[i]; if (trns && trns[1] === r) a = 0; }
    else if (ct === 4) { r = g = b = px[2 * i]; a = px[2 * i + 1]; }
    else { const k = px[i]; r = plte[3 * k]; g = plte[3 * k + 1]; b = plte[3 * k + 2]; if (trns && k < trns.length) a = trns[k]; }
    rgba[4 * i] = r; rgba[4 * i + 1] = g; rgba[4 * i + 2] = b; rgba[4 * i + 3] = a;
  }
  return { width, height, rgba };
}

export function ihdr(width, height, ct) {
  const b = new Uint8Array(13);
  const dv = new DataView(b.buffer);
  dv.setUint32(0, width); dv.setUint32(4, height);
  b[8] = 8; b[9] = ct; b[10] = 0; b[11] = 0; b[12] = 0;
  return b;
}

export function pngOf(chunks) {
  let size = 8;
  for (const [, d] of chunks) size += 12 + d.length;
  const out = new Uint8Array(size);
  const dv = new DataView(out.buffer);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const [type, d] of chunks) {
    dv.setUint32(at, d.length);
    for (let k = 0; k < 4; k++) out[at + 4 + k] = type.charCodeAt(k);
    out.set(d, at + 8);
    dv.setUint32(at + 8 + d.length, crc32(out, at + 4, at + 8 + d.length));
    at += 12 + d.length;
  }
  return out;
}
