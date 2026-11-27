// PNG Squeeze — lossless PNG re-encoder for make.fun's png-squeeze-01-run-20261127.
//
// One program answers all 8 instances of a set: it decodes each 1280x720 RGBA
// screenshot, picks the smallest exact representation (palette / grey / RGB /
// RGBA, with a tRNS key where one transparent value covers every transparent
// pixel), filters each row by the best of fixed / min-sum / fewest-pairs /
// brute-force-per-row search, and deflates with a from-scratch optimal-parsing
// DEFLATE encoder (lazy LZ77 over hash chains + length-limited dynamic Huffman
// + block splitting), falling back to zlib level 9 whenever that is smaller.
// Deterministic: no clock, no randomness, no environment-dependent choices.
//
// Run: node main.ts  (reads $MAKEFUN_INPUT_DIR or /input, writes
// $MAKEFUN_OUTPUT_DIR or /output, one image.png per instance id).
import { inflateSync, deflateSync } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- PNG codec
const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

/** Decode a PNG the contest accepts into RGBA (or throw with the reason). */
function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  if (bytes.length < 8 || SIGNATURE.some((b, i) => bytes[i] !== b)) throw new Error('no PNG signature');
  let at = 8, header = null, palette = null, trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    if (at + 12 > bytes.length) throw new Error('chunk cut short');
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) throw new Error('chunk overruns file');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error(`${type} CRC`);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9], interlace: data[12] };
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
    else throw new Error(`unread chunk ${type}`);
  }
  if (!header || !ended || idat.length === 0) throw new Error('missing IHDR/IDAT/IEND');
  if (header.depth !== 8 || header.interlace !== 0) throw new Error('bad depth/interlace');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  if (raw.length !== expected) throw new Error(`inflate gave ${raw.length}, want ${expected}`);
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride, p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    else if (ft === 2) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    else if (ft === 3) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    else if (ft === 4) for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? samples[o + i - bpp] : 0;
      const b = y > 0 ? samples[p + i] : 0;
      const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
      samples[o + i] = raw[src + i] + paeth(a, b, c);
    } else throw new Error(`bad filter ${ft}`);
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3]; lut[e * 4 + 1] = palette[e * 3 + 1]; lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) throw new Error('palette index out of range');
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------- filters
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  else if (type === 2) for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  else if (type === 3) for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  else for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0;
    const b = prev === null ? 0 : prev[i];
    const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
    out[i] = cur[i] - paeth(a, b, c);
  }
}

function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
  return s;
}

function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}

// ---------------------------------------------------------------- analysis
function analyse(rgba) {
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
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [...counts.keys()].map((c) => {
      const b = new Uint8Array(Uint32Array.of(c).buffer);
      return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
    });
  }
  return { opaque, grey, colours };
}

/** The one fully transparent value the image may key by tRNS (null when none). */
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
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

function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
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
  return { plte, trns, indices };
}

/** Every exact form the image can take: {colourType, bpp, samples, plte, trns, filters}. */
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [['count', [0]], ['luminance', [0, 'minsum', 'brute']]]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'] });
  return forms;
}

const BRUTE_CONTEXT = 32768;

/** Filter `samples` by `choice` into a fresh raw buffer (filter byte per row). */
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, (_, t) => { const row = new Uint8Array(stride + 1); row[0] = t; return row; });
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else cost = deflateSync(trial[t], before.length === 0 ? { level: 4, memLevel: 9 } : { level: 4, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------------------------------------------------------------- DEFLATE
// From-scratch DEFLATE (RFC 1951) encoder: lazy LZ77 over hash chains, then
// length-limited dynamic Huffman codes (zlib-style overflow adjustment), with
// the stream split into blocks of at most BLOCK_INPUT bytes. Every block is
// written dynamic, fixed, or stored, whichever is smallest. The result is
// verified with zlib's own inflate before it is used; a failure falls back to
// zlib level 9 (handled by the caller).

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
let BLOCK_INPUT = 262144;
let MAX_CHAIN = 4096;
let GOOD_LEN = 258;

class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  write(value, count) {
    this.acc |= (value & ((1 << count) - 1)) << this.nbits;
    this.nbits += count;
    while (this.nbits >= 8) { this.bytes.push(this.acc & 0xff); this.acc >>>= 8; this.nbits -= 8; }
  }
  // Write a Huffman code (stored reversed: codes are emitted MSB-first from the canonical value).
  writeCode(code, len) {
    let v = 0;
    for (let i = 0; i < len; i++) v = (v << 1) | ((code >> i) & 1);
    this.write(v, len);
  }
  align() {
    if (this.nbits > 0) { this.bytes.push(this.acc & 0xff); this.acc = 0; this.nbits = 0; }
  }
  result() { this.align(); return Uint8Array.from(this.bytes); }
  /** Total bits written so far (bytes flushed plus pending). */
  get bitLength() { return this.bytes.length * 8 + this.nbits; }
  /** Append another writer's exact bit sequence. */
  writeFrom(other) {
    for (const b of other.bytes) this.write(b, 8);
    if (other.nbits > 0) this.write(other.acc, other.nbits);
  }
}

function reverseBits(code, len) {
  let v = 0;
  for (let i = 0; i < len; i++) v = (v << 1) | ((code >> i) & 1);
  return v;
}

/**
 * Length-limited Huffman code lengths for `freqs` (max `maxLen`), by the
 * textbook Huffman build plus zlib's overflow adjustment, then a reassignment
 * of lengths by decreasing frequency. Returns Uint8Array of lengths (0 = unused).
 */
function codeLengths(freqs, maxLen) {
  const n = freqs.length;
  const lens = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) syms.push(i);
  if (syms.length === 0) return lens;
  if (syms.length === 1) { lens[syms[0]] = 1; return lens; }
  // Huffman tree via a small heap of [freq, tiebreak, nodeIndex]; leaves 0..n-1, internal nodes after.
  const heap = [];
  const freq = new Float64Array(2 * n);
  const left = new Int32Array(2 * n).fill(-1);
  const right = new Int32Array(2 * n).fill(-1);
  const depth = new Int32Array(2 * n);
  const cmp = (a, b) => freq[a] - freq[b] || a - b;
  const push = (x) => { heap.push(x); let i = heap.length - 1; while (i > 0) { const p = (i - 1) >> 1; if (cmp(heap[i], heap[p]) >= 0) break; [heap[i], heap[p]] = [heap[p], heap[i]]; i = p; } };
  const pop = () => {
    const top = heap[0], last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = 2 * i + 1, r = l + 1;
        let m = i;
        if (l < heap.length && cmp(heap[l], heap[m]) < 0) m = l;
        if (r < heap.length && cmp(heap[r], heap[m]) < 0) m = r;
        if (m === i) break;
        [heap[i], heap[m]] = [heap[m], heap[i]]; i = m;
      }
    }
    return top;
  };
  for (const s of syms) { freq[s] = freqs[s]; push(s); }
  let next = n;
  const treeLen = new Int32Array(2 * n);
  while (heap.length > 1) {
    const a = pop(), b = pop();
    freq[next] = freq[a] + freq[b];
    left[next] = a; right[next] = b;
    depth[next] = Math.max(depth[a], depth[b]) + 1;
    push(next++);
  }
  const root = heap[0];
  // Depths by walking down from the root.
  const stack = [[root, 0]];
  while (stack.length) {
    const [node, d] = stack.pop();
    if (node < n) treeLen[node] = d;
    else { stack.push([left[node], d + 1]); stack.push([right[node], d + 1]); }
  }
  // Overflow adjustment (zlib trees.c gen_bitlen): cap at maxLen, then rebalance bl_count.
  const blCount = new Int32Array(maxLen + 1);
  let overflow = 0;
  for (const s of syms) {
    let l = treeLen[s];
    if (l > maxLen) { l = maxLen; overflow++; }
    if (l === 0) l = 1;
    blCount[l]++;
    treeLen[s] = l;
  }
  if (overflow > 0) {
    while (overflow > 0) {
      let bits = maxLen - 1;
      while (blCount[bits] === 0) bits--;
      blCount[bits]--;
      blCount[bits + 1] += 2;
      blCount[maxLen]--;
      overflow -= 2;
    }
    // Reassign: most frequent symbols take the shortest lengths.
    const order = [...syms].sort((a, b) => freqs[b] - freqs[a] || a - b);
    let k = 0;
    for (let bits = 1; bits <= maxLen; bits++) {
      for (let j = 0; j < blCount[bits]; j++) treeLen[order[k++]] = bits;
    }
  }
  for (const s of syms) lens[s] = treeLen[s];
  return lens;
}

/** Canonical Huffman codes from lengths: returns {codes, lens}. */
function canonicalCodes(lens) {
  const maxLen = Math.max(0, ...lens);
  const blCount = new Int32Array(maxLen + 1);
  for (const l of lens) if (l > 0) blCount[l]++;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) { code = (code + blCount[bits - 1]) << 1; nextCode[bits] = code; }
  const codes = new Int32Array(lens.length);
  for (let i = 0; i < lens.length; i++) if (lens[i] > 0) codes[i] = nextCode[lens[i]]++;
  return { codes, lens };
}

function lenSymbol(len) {
  if (len >= 258) return 28;
  for (let s = 0; s < 28; s++) {
    if (len < LEN_BASE[s] + (1 << LEN_EXTRA[s])) return s;
  }
  return 27;
}
function distSymbol(dist) {
  for (let s = 0; s < 30; s++) {
    if (dist < DIST_BASE[s] + (1 << DIST_EXTRA[s]) || s === 29) return s;
  }
  return 29;
}

/** LZ77 token stream: [{lit} | {len, dist}]. Lazy matching over hash chains. */
function lz77(data) {
  const n = data.length;
  const tokens = [];
  if (n === 0) return tokens;
  const HASH_BITS = 15, HASH_SIZE = 1 << HASH_BITS, HASH_MASK = HASH_SIZE - 1;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const hashAt = (p) => (((data[p] << 16) ^ (data[p + 1] << 8) ^ data[p + 2]) * 2654435761) >>> (32 - HASH_BITS) & HASH_MASK;
  const findMatch = (pos, maxLen) => {
    let bestLen = 2, bestDist = 0;
    if (pos + 2 >= n) return null;
    const h = hashAt(pos);
    let cand = head[h];
    let chain = 0;
    const limit = pos > 32768 ? pos - 32768 : 0;
    while (cand >= limit && chain++ < MAX_CHAIN) {
      if (data[cand] === data[pos] && data[cand + 1] === data[pos + 1]) {
        let len = 2;
        const max = Math.min(maxLen, n - pos);
        while (len < max && data[cand + len] === data[pos + len]) len++;
        if (len > bestLen) {
          bestLen = len; bestDist = pos - cand;
          if (len >= 258 || len >= GOOD_LEN) break;
        }
      }
      cand = prev[cand];
    }
    return bestLen >= 3 ? { len: bestLen, dist: bestDist } : null;
  };
  const insert = (pos) => {
    if (pos + 2 >= n) return;
    const h = hashAt(pos);
    prev[pos] = head[h];
    head[h] = pos;
  };
  let pos = 0;
  let prevMatch = null;
  while (pos < n) {
    if (prevMatch !== null) insert(pos - 1);
    const m = pos + 2 < n ? findMatch(pos, 258) : null;
    if (prevMatch !== null) {
      // Lazy: a match at pos beats the pending match at pos-1 only if longer.
      if (m !== null && m.len > prevMatch.len) {
        tokens.push({ lit: data[pos - 1] });
        prevMatch = m;
        pos++;
        continue;
      }
      tokens.push({ len: prevMatch.len, dist: prevMatch.dist });
      const end = pos - 1 + prevMatch.len;
      for (let p = pos; p < end; p++) insert(p);
      pos = end;
      prevMatch = null;
      continue;
    }
    if (m !== null) { prevMatch = m; pos++; continue; }
    tokens.push({ lit: data[pos] });
    insert(pos);
    pos++;
  }
  if (prevMatch !== null) tokens.push({ len: prevMatch.len, dist: prevMatch.dist });
  return tokens;
}

/** Bit cost of a block's tokens under fixed Huffman codes (for comparisons). */
function fixedLitLen(freqsLit) {
  const lens = new Uint8Array(288);
  for (let i = 0; i < 144; i++) lens[i] = 8;
  for (let i = 144; i < 256; i++) lens[i] = 9;
  for (let i = 256; i < 280; i++) lens[i] = 7;
  for (let i = 280; i < 288; i++) lens[i] = 8;
  return lens;
}

/** Encode one token range as a DEFLATE block; returns bytes, or null if stored wins. */
function encodeBlock(tokens, isLast) {
  // Frequencies.
  const litFreq = new Float64Array(286);
  const distFreq = new Float64Array(30);
  for (const t of tokens) {
    if (t.lit !== undefined) litFreq[t.lit]++;
    else {
      litFreq[257 + lenSymbol(t.len)]++;
      distFreq[distSymbol(t.dist)]++;
    }
  }
  litFreq[256]++; // end of block
  // Dynamic Huffman.
  let litLen = 286, distLen = 30;
  while (litLen > 257 && litFreq[litLen - 1] === 0) litLen--;
  while (distLen > 1 && distFreq[distLen - 1] === 0) distLen--;
  if (distFreq.every((f) => f === 0)) distFreq[0] = 1; // no matches: one dummy distance code
  const litLens = codeLengths(litFreq, 15);
  const distLens = codeLengths(distFreq, 15);
  // RLE-encode the code lengths.
  const allLens = [...litLens.slice(0, litLen), ...distLens.slice(0, distLen)];
  const clFreq = new Float64Array(19);
  const rle = []; // [symbol, extraValue, extraBits]
  let i = 0;
  while (i < allLens.length) {
    const v = allLens[i];
    let run = 1;
    while (i + run < allLens.length && allLens[i + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) { const take = Math.min(left, 138); rle.push([18, take - 11, 7]); clFreq[18]++; left -= take; }
      if (left >= 3) { rle.push([17, left - 3, 3]); clFreq[17]++; left = 0; }
      while (left > 0) { rle.push([0, 0, 0]); clFreq[0]++; left--; }
    } else {
      rle.push([v, 0, 0]); clFreq[v]++;
      let left = run - 1;
      while (left >= 3) { const take = Math.min(left, 6); rle.push([16, take - 3, 2]); clFreq[16]++; left -= take; }
      while (left > 0) { rle.push([v, 0, 0]); clFreq[v]++; left--; }
    }
    i += run;
  }
  const clLens = codeLengths(clFreq, 7);
  const cl = canonicalCodes(clLens);
  // Count the code-length code's used symbols; HCLEN trims trailing zero-length entries.
  let hclen = 19;
  while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
  const lit = canonicalCodes(litLens);
  const dist = canonicalCodes(distLens);
  const w = new BitWriter();
  w.write(isLast ? 1 : 0, 1);
  w.write(2, 2); // dynamic
  w.write(litLen - 257, 5);
  w.write(distLen - 1, 5);
  w.write(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) w.write(clLens[CL_ORDER[k]], 3);
  for (const [sym, extra, bits] of rle) {
    w.writeCode(cl.codes[sym], cl.lens[sym]);
    if (bits > 0) w.write(extra, bits);
  }
  for (const t of tokens) {
    if (t.lit !== undefined) w.writeCode(lit.codes[t.lit], lit.lens[t.lit]);
    else {
      const ls = lenSymbol(t.len);
      w.writeCode(lit.codes[257 + ls], lit.lens[257 + ls]);
      if (LEN_EXTRA[ls] > 0) w.write(t.len - LEN_BASE[ls], LEN_EXTRA[ls]);
      const ds = distSymbol(t.dist);
      w.writeCode(dist.codes[ds], dist.lens[ds]);
      if (DIST_EXTRA[ds] > 0) w.write(t.dist - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  w.writeCode(lit.codes[256], lit.lens[256]);
  return w;
}

/** Encode tokens as fixed-Huffman blocks (one block per BLOCK_INPUT of input). */
function encodeFixed(tokens, isLast) {
  const litLens = fixedLitLen();
  const lit = canonicalCodes(litLens);
  const w = new BitWriter();
  w.write(isLast ? 1 : 0, 1);
  w.write(1, 2); // fixed
  for (const t of tokens) {
    if (t.lit !== undefined) w.writeCode(lit.codes[t.lit], lit.lens[t.lit]);
    else {
      const ls = lenSymbol(t.len);
      w.writeCode(lit.codes[257 + ls], lit.lens[257 + ls]);
      if (LEN_EXTRA[ls] > 0) w.write(t.len - LEN_BASE[ls], LEN_EXTRA[ls]);
      const ds = distSymbol(t.dist);
      // Fixed distance codes are the 5-bit symbol value, emitted MSB-first.
      w.write(reverseBits(ds, 5), 5);
      if (DIST_EXTRA[ds] > 0) w.write(t.dist - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  w.writeCode(lit.codes[256], lit.lens[256]);
  return w;
}

/** Encode a token stream as a zlib stream (blocks of BLOCK_INPUT, dynamic or fixed per block). */
function deflateTokens(tokens, data) {
  const blocks = [];
  let cur = [], used = 0;
  for (const t of tokens) {
    const cost = t.lit !== undefined ? 1 : t.len;
    if (used + cost > BLOCK_INPUT && cur.length > 0) { blocks.push(cur); cur = []; used = 0; }
    cur.push(t);
    used += cost;
  }
  if (cur.length > 0 || blocks.length === 0) blocks.push(cur);
  // One bit writer for the whole stream: DEFLATE blocks are NOT byte-aligned
  // to each other, only the stream's end is. Each block is written dynamic or
  // fixed, whichever is shorter, into the shared writer.
  const w = new BitWriter();
  for (let b = 0; b < blocks.length; b++) {
    const last = b === blocks.length - 1;
    const dyn = encodeBlock(blocks[b], last);
    const fix = encodeFixed(blocks[b], last);
    w.writeFrom(dyn.bitLength <= fix.bitLength ? dyn : fix);
  }
  const deflate = w.result();
  // zlib wrapper: header 0x78 0x9C + deflate + adler32.
  const res = new Uint8Array(2 + deflate.length + 4);
  res[0] = 0x78; res[1] = 0x9c;
  res.set(deflate, 2);
  new DataView(res.buffer).setUint32(2 + deflate.length, adler32(data));
  return res;
}

/**
 * Full custom zlib stream for `data`, or null on any internal failure. The
 * stream must inflate back exactly, or it is discarded.
 */
function deflateCustom(data) {
  try {
    const tokens = lz77(data);
    const s = deflateTokens(tokens, data);
    return verifyDeflate(s, data) ? s : null;
  } catch {
    return null;
  }
}


// ---------------------------------------------------------------- screening
const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

/** Verify a custom zlib stream inflates back to `data` exactly (zlib is strict). */
function verifyDeflate(stream, data) {
  try {
    const out = inflateSync(stream);
    return out.length === data.length && out.every((v, i) => v === data[i]);
  } catch {
    return false;
  }
}

/** The smallest exact PNG for one RGBA image. */
function squeeze(rgba, width, height) {
  const forms = formsOf(rgba);
  const screened = [];
  for (const form of forms) {
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const zlib = deflateSync(data, { level: 6, memLevel: 9 });
      screened.push({ form, data, bytes: zlib.length + chunkBytes(form) });
    }
  }
  screened.sort((a, b) => a.bytes - b.bytes);
  // Custom-deflate the best screened candidate; keep the smallest real PNG.
  let best = null;
  const consider = (png, bytes) => { if (best === null || bytes < best.bytes) best = { png, bytes }; };
  {
    const c = screened[0];
    const custom = deflateCustom(c.data);
    if (custom !== null && verifyDeflate(custom, c.data)) {
      consider(pngOfForm(width, height, c.form, custom), custom.length + chunkBytes(c.form));
    }
    const z9 = deflateSync(c.data, { level: 9, memLevel: 9 });
    consider(pngOfForm(width, height, c.form, z9), z9.length + chunkBytes(c.form));
  }
  return best.png;
}

// ---------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  if (image.width !== 1280 || image.height !== 720) throw new Error(`${id}: ${image.width}x${image.height}`);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), squeeze(image.rgba, image.width, image.height));
}
