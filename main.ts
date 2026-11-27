// png-squeeze-01: a lossless PNG recompressor. One program answers 8 drawn 1280x720 RGBA screenshots in a
// single 60 s run: colour-type and palette reduction, per-row filter search, and an optimal-parsing DEFLATE
// encoder written here in pure JavaScript (hash-chain match finder, dynamic-programming parse, length-limited
// Huffman codes, per-block code choice), with Node zlib level 9 as a second candidate. Everything is
// deterministic: fixed work budgets, no clock, no randomness. Inputs come from MAKEFUN_INPUT_DIR, outputs go
// to MAKEFUN_OUTPUT_DIR. Node 22, builtins only.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync, constants as zlibConstants } from 'node:zlib';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const W = 1280;
const H = 720;

// ---- CRC-32 (PNG chunk checksums) and Adler-32 (zlib stream checksums) ----
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32(bytes) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length; ) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---- LSB-first bit writer for DEFLATE streams ----
class BitWriter {
  constructor() {
    this.out = [];
    this.acc = 0;
    this.nbits = 0;
  }
  // Write the low `count` bits of value, least significant bit first. count <= 15.
  put(value, count) {
    this.acc |= (value & ((1 << count) - 1)) << this.nbits;
    this.nbits += count;
    while (this.nbits >= 8) {
      this.out.push(this.acc & 0xff);
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  // Pad to a byte boundary with zero bits and return the bytes so far.
  bytes() {
    if (this.nbits > 0) {
      this.out.push(this.acc & 0xff);
      this.acc = 0;
      this.nbits = 0;
    }
    return Uint8Array.from(this.out);
  }
}

// ---- PNG file writing: signature + chunks, each with length, type and CRC ----
const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);

function pngOf(chunks) {
  let size = SIG.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let k = 0; k < 4; k++) out[at + 4 + k] = type.charCodeAt(k);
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

// ---- PNG filters (PNG spec section 12) ----
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// Filter one row: cur is stride samples, prev the row above (or null), bpp bytes per pixel.
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

// Sum of a filtered row's bytes read as signed values: the minimum-sum heuristic's cost.
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// ---- PNG decoding: any 8-bit non-interlaced PNG of colour type 0, 2, 3, 4 or 6, expanded to RGBA ----
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

function decodePng(bytes) {
  const fail = (why) => ({ ok: false, why });
  if (!(bytes instanceof Uint8Array)) return fail('not bytes');
  if (bytes.length < 8 || SIG.some((b, i) => bytes[i] !== b)) return fail('no PNG signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) return fail('bytes after IEND');
    if (at + 12 > bytes.length) return fail('chunk cut short');
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) return fail('chunk length past end');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) return fail(type + ' CRC');
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      if (header !== null) return fail('IHDR twice');
      if (len !== 13) return fail('IHDR not 13 bytes');
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9] };
      if (header.depth !== 8) return fail('bit depth not 8');
      if (!Object.hasOwn(CHANNELS, header.colourType)) return fail('bad colour type');
      if (data[10] !== 0 || data[11] !== 0 || data[12] !== 0) return fail('compression/filter/interlace');
    } else if (type === 'PLTE') {
      if (palette !== null || header === null || header.colourType !== 3 || idat.length > 0) return fail('bad PLTE');
      if (len === 0 || len % 3 !== 0 || len > 768) return fail('bad PLTE length');
      palette = data;
    } else if (type === 'tRNS') {
      if (trns !== null || header === null || idat.length > 0) return fail('bad tRNS');
      const ct = header.colourType;
      if (ct === 3) {
        if (palette === null || len > palette.length / 3) return fail('bad palette tRNS');
      } else if (ct === 0 || ct === 2) {
        if (len !== (ct === 0 ? 2 : 6)) return fail('bad key tRNS length');
      } else return fail('tRNS with colour type ' + ct);
      trns = data;
    } else if (type === 'IDAT') {
      if (header === null || (header.colourType === 3 && palette === null)) return fail('bad IDAT');
      idat.push(data);
    } else if (type === 'IEND') {
      if (len !== 0) return fail('IEND not empty');
      ended = true;
    } else {
      return fail('unexpected chunk ' + type);
    }
  }
  if (!ended || header === null || idat.length === 0) return fail('missing IHDR/IDAT/IEND');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  let raw;
  try {
    raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  } catch (e) {
    return fail('IDAT inflate failed: ' + String(e && e.message).split('\n')[0]);
  }
  if (raw.length !== expected) return fail('IDAT inflates to ' + raw.length + ', not ' + expected);
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) return fail('row ' + y + ' filter ' + ft);
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) {
      samples.set(raw.subarray(src, src + stride), o);
    } else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) {
        samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
      }
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) {
    rgba.set(samples);
  } else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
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
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) return fail('palette index ' + e);
      rgba[d] = lut[e * 4];
      rgba[d + 1] = lut[e * 4 + 1];
      rgba[d + 2] = lut[e * 4 + 2];
      rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { ok: true, width, height, rgba };
}

// ---- Image analysis: opaque? grey? at most 256 colours? ----
// A colour's key packs its four channels into one 32-bit number, built from the bytes (never from a word,
// so the result does not depend on the machine's byte order).
function colourKey(r, g, b, a) {
  return (((r * 256 + g) * 256 + b) * 256 + a) >>> 0;
}

function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  const firstSeen = [];
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d];
    const g = rgba[d + 1];
    const b = rgba[d + 2];
    const a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      const k = colourKey(r, g, b, a);
      const c = counts.get(k);
      if (c === undefined) {
        if (counts.size === 256) {
          many = true;
        } else {
          counts.set(k, 1);
          firstSeen.push(k);
        }
      } else {
        counts.set(k, c + 1);
      }
    }
  }
  let colours = null;
  if (!many) {
    colours = firstSeen.map((k, idx) => ({
      r: (k >>> 24) & 0xff,
      g: (k >>> 16) & 0xff,
      b: (k >>> 8) & 0xff,
      a: k & 0xff,
      key: k,
      count: counts.get(k),
      first: idx,
    }));
  }
  return { opaque, grey, colours };
}

// The one fully transparent value the image may key by tRNS instead of carrying an alpha channel: every
// non-opaque pixel is exactly that value at alpha 0, and no opaque pixel has that value. Null otherwise.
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

// The image's samples in colour type ct (0, 2, 4 or 6) from its RGBA.
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// A palette's entries in trial order: transparent entries first (by alpha), then by `order` — by count,
// by luminance, or by first appearance.
function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  return [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0;
    const tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.key - y.key;
    if (order === 'first') return x.first - y.first;
    return y.count - x.count || x.key - y.key;
  });
}

function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.key, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    indices[i] = index.get(colourKey(rgba[d], rgba[d + 1], rgba[d + 2], rgba[d + 3]));
  }
  return { plte, trns, indices };
}

// ---- Filter search: fixed filters, minimum-sum, fewest-pairs, and brute force ----
// How many bytes written before a row brute force compresses its trials after.
const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

// The raw data of an image of `samples` (height rows of width x bpp samples), each row behind its filter
// byte, by `choice`: a filter type (0 to 4) for every row, or 'minsum', 'pairs' or 'brute'. Written into
// `raw` when given; the lower filter type wins every tie.
function filtered(samples, width, height, bpp, choice, raw) {
  const stride = width * bpp;
  if (raw === undefined) raw = new Uint8Array(height * (stride + 1));
  const trial = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    trial.push(row);
  }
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
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else {
        cost = deflateSync(
          trial[t],
          before.length === 0
            ? { level: BRUTE_LEVEL, memLevel: 9 }
            : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before },
        ).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// The filter choices each form is screened with.
const FILTERS = {
  palette: [0],
  paletteByLuminance: [0, 'minsum', 'brute'],
  paletteFirst: [0, 'minsum'],
  channels: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'],
};

// The forms an image can be written in: each {colourType, bpp, samples, plte, trns, filters}. A palette
// image is not tried in RGB or RGBA form — a palette holds it in a third of the bytes or less.
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [
      ['count', FILTERS.palette],
      ['luminance', FILTERS.paletteByLuminance],
      ['first', FILTERS.paletteFirst],
    ]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: FILTERS.channels });
  return forms;
}

// The bytes a form's PLTE and tRNS chunks take in its file (12 bytes of length, type and CRC around each).
function chunkBytes(form) {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

const SCREEN = { level: 6, memLevel: 8, strategy: zlibConstants.Z_DEFAULT_STRATEGY };

// The screen's winner for an image: its form, filter choice and filtered data, zlib's stream of it at
// level 6 and its weight (that stream's bytes plus its form's PLTE and tRNS chunks); the first on a tie.
function screen(rgba, width, height) {
  let best = null;
  let spare = null;
  for (const form of formsOf(rgba)) {
    const size = height * (width * form.bpp + 1);
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(
        form.samples,
        width,
        height,
        form.bpp,
        choice,
        spare !== null && spare.length === size ? spare : new Uint8Array(size),
      );
      spare = null;
      const zlib = deflateSync(data, SCREEN);
      const bytes = zlib.length + chunks;
      if (best === null || bytes < best.bytes) {
        if (best !== null) spare = best.data;
        best = { form, choice, data, zlib: new Uint8Array(zlib.buffer, zlib.byteOffset, zlib.length), bytes };
      } else {
        spare = data;
      }
    }
  }
  return best;
}

// The PNG of an image of `form` whose IDAT holds the zlib stream `idat`.
function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---- DEFLATE: length and distance code tables (RFC 1951 section 3.2.5) ----
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

// Length-code index (0..28) for a match length 3..258.
const LEN_CODE = (() => {
  const t = new Int32Array(259);
  for (let i = 0; i < 29; i++) {
    const lo = LEN_BASE[i];
    const hi = i === 28 ? 258 : LEN_BASE[i + 1] - 1;
    for (let l = lo; l <= hi; l++) t[l] = i;
  }
  return t;
})();

// Distance-code index (0..29) for a distance 1..32768.
const DIST_CODE = (() => {
  const t = new Int32Array(32769);
  for (let i = 0; i < 30; i++) {
    const lo = DIST_BASE[i];
    const hi = i === 29 ? 32768 : DIST_BASE[i + 1] - 1;
    for (let d = lo; d <= hi; d++) t[d] = i;
  }
  return t;
})();

// ---- Huffman code lengths from frequencies, capped at maxBits (zlib's gen_bitlen method) ----
function buildLengths(freq, maxBits) {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) {
    lengths[syms[0]] = 1;
    return lengths;
  }
  // Smallest-first heap of tree nodes.
  const heap = syms.map((s) => ({ freq: freq[s], sym: s, left: null, right: null }));
  const heapPush = (node) => {
    heap.push(node);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (heap[p].freq <= heap[i].freq) break;
      const t = heap[p];
      heap[p] = heap[i];
      heap[i] = t;
      i = p;
    }
  };
  const heapPop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1;
        const r = l + 1;
        let m = i;
        if (l < heap.length && heap[l].freq < heap[m].freq) m = l;
        if (r < heap.length && heap[r].freq < heap[m].freq) m = r;
        if (m === i) break;
        const t = heap[m];
        heap[m] = heap[i];
        heap[i] = t;
        i = m;
      }
    }
    return top;
  };
  for (let i = (heap.length >> 1) - 1; i >= 0; i--) {
    // heapify down from i
    let j = i;
    for (;;) {
      const l = j * 2 + 1;
      const r = l + 1;
      let m = j;
      if (l < heap.length && heap[l].freq < heap[m].freq) m = l;
      if (r < heap.length && heap[r].freq < heap[m].freq) m = r;
      if (m === j) break;
      const t = heap[m];
      heap[m] = heap[j];
      heap[j] = t;
      j = m;
    }
  }
  while (heap.length > 1) {
    const a = heapPop();
    const b = heapPop();
    heapPush({ freq: a.freq + b.freq, sym: -1, left: a, right: b });
  }
  const root = heap[0];
  const blCount = new Int32Array(maxBits + 1);
  const stack = [[root, 0]];
  while (stack.length > 0) {
    const [node, d] = stack.pop();
    if (node.sym >= 0) {
      lengths[node.sym] = d;
      if (d <= maxBits) blCount[d]++;
    } else {
      stack.push([node.left, d + 1], [node.right, d + 1]);
    }
  }
  // Overflow: more codes at some length than the cap allows. Move codes down the way zlib does, then
  // reassign lengths by decreasing frequency so the shortest lengths go to the most frequent symbols.
  let overflow = 0;
  for (let i = 0; i < n; i++) {
    if (lengths[i] > maxBits) {
      overflow++;
      lengths[i] = maxBits;
      blCount[maxBits]++;
    }
  }
  // blCount currently holds counts for lengths <= maxBits plus the clamped ones; recompute cleanly.
  if (overflow > 0) {
    blCount.fill(0);
    for (let i = 0; i < n; i++) if (lengths[i] > 0) blCount[lengths[i]]++;
    while (overflow > 0) {
      let bits = maxBits - 1;
      while (bits >= 1 && blCount[bits] === 0) bits--;
      blCount[bits]--;
      blCount[bits + 1] += 2;
      blCount[maxBits]--;
      overflow -= 2;
    }
    const order = syms.slice().sort((a, b) => freq[b] - freq[a] || a - b);
    let at = 0;
    for (let bits = 1; bits <= maxBits; bits++) {
      for (let k = 0; k < blCount[bits]; k++) lengths[order[at++]] = bits;
    }
  }
  return lengths;
}

// Is a Huffman length set a complete code the decoder accepts? Kraft sum exactly 1, except a
// single-symbol code (length 1), which the decoder allows for literal/distance alphabets. The
// length-limited rebalancing in buildLengths can leave a code over-subscribed when overflowed
// leaves sit deeper than maxBits+1 (measured on a grey image's code-length code: Kraft 1.007813,
// decoder error "invalid code lengths set"). Callers that EMIT a code must check this; the
// optimal-parse cost model may use the lengths as-is (they are only costs there).
function codeValid(lengths, maxBits) {
  let count = 0;
  let kraft = 0;
  for (let i = 0; i < lengths.length; i++) {
    if (lengths[i] > 0) {
      count++;
      kraft += 1 << (maxBits - lengths[i]);
    }
  }
  if (count === 0) return false;
  if (count === 1) return true;
  return kraft === 1 << maxBits;
}

// Canonical Huffman codes from lengths, each code bit-reversed so it can be emitted LSB-first.
function canonicalCodes(lengths) {
  const n = lengths.length;
  const blCount = new Int32Array(16);
  for (let i = 0; i < n; i++) blCount[lengths[i]]++;
  blCount[0] = 0;
  const nextCode = new Int32Array(16);
  let code = 0;
  for (let bits = 1; bits <= 15; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Int32Array(n);
  for (let s = 0; s < n; s++) {
    const len = lengths[s];
    if (len === 0) continue;
    let c = nextCode[len]++;
    let r = 0;
    for (let k = 0; k < len; k++) {
      r = (r << 1) | (c & 1);
      c >>= 1;
    }
    codes[s] = r;
  }
  return codes;
}

// Fixed Huffman codes (RFC 1951 section 3.2.6), bit-reversed for LSB-first emission.
const FIXED_LIT = (() => {
  const lens = new Uint8Array(288);
  const codes = new Int32Array(288);
  for (let s = 0; s < 288; s++) {
    let c;
    let len;
    if (s < 144) {
      c = 0x30 + s;
      len = 8;
    } else if (s < 256) {
      c = 0x190 + (s - 144);
      len = 9;
    } else if (s < 280) {
      c = s - 256;
      len = 7;
    } else {
      c = 0xc0 + (s - 280);
      len = 8;
    }
    lens[s] = len;
    let r = 0;
    for (let k = 0; k < len; k++) {
      r = (r << 1) | (c & 1);
      c >>= 1;
    }
    codes[s] = r;
  }
  return { lens, codes };
})();
const FIXED_DIST = (() => {
  const lens = new Uint8Array(32).fill(5);
  const codes = new Int32Array(32);
  for (let s = 0; s < 32; s++) {
    let c = s;
    let r = 0;
    for (let k = 0; k < 5; k++) {
      r = (r << 1) | (c & 1);
      c >>= 1;
    }
    codes[s] = r;
  }
  return { lens, codes };
})();

// ---- LZ77 match finder: 3-byte hash chains, queried on demand and cached ----
// Positions are inserted into the chains as the query pointer advances, so a query at pos sees every
// earlier position as a candidate. A match is seeded from the previous position's match (a match of
// length L at pos-1 continues as L-1 at pos, same distance), which makes the chain walk cheap exactly
// where matches are long; the walk goes deep only where the seed is short.
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const CHAIN_MAX = 512;
const MAX_MATCH = 258;
const MAX_DIST = 32768;

function hash3(d, p) {
  const v = (d[p] << 16) | (d[p + 1] << 8) | d[p + 2];
  return (Math.imul(v, 2654435761) >>> 17) & (HASH_SIZE - 1);
}

function makeMatcher(data) {
  const n = data.length;
  return {
    data,
    head: new Int32Array(HASH_SIZE).fill(-1),
    prev: new Int32Array(n).fill(-1),
    mLen: new Int16Array(n).fill(-1),
    mDist: new Int32Array(n),
    // Second candidate per position: the nearest match (shortest distance, Zopfli's sublen idea).
    // The longest match alone forces the parse to pay a far distance for a long run; the nearest
    // match is often much cheaper per bit. Both are cached the same way as the longest.
    mLen2: new Int16Array(n).fill(-1),
    mDist2: new Int32Array(n),
  };
}

// The longest match at pos (its length; 0 where there is none). The length and distance are cached
// in m.mLen / m.mDist; a second call for the same position costs nothing. A position joins the
// chains only after its own query, so it can never match against itself, and the chains hold only
// positions already queried — the dynamic-programming pass queries in order, so by the time it asks
// about a position every earlier position is a candidate. Also records the nearest match
// (m.mLen2 / m.mDist2): the first chain candidate that matches, which is the shortest distance for
// its length — the parse tries both, so a short near match can beat a long far one.
function matchAt(m, pos) {
  const data = m.data;
  const n = data.length;
  if (m.mLen[pos] >= 0) return m.mLen[pos];
  if (pos + 2 >= n) {
    m.mLen[pos] = 0;
    m.mLen2[pos] = 0;
    return 0;
  }
  // Seed from the previous position's match: it continues here, one byte shorter. The seed is
  // NOT extended to full length here: extending it locked in a far match and hid nearer ones,
  // and cost ~3.5x the parse time on the practice set (measured on i003/i007). The chain walk
  // below re-finds long matches; the seed only decays by one per position, which the walk corrects.
  let bestLen = 0;
  let bestDist = 0;
  let nearLen = 0;
  let nearDist = 0;
  const maxLen = Math.min(MAX_MATCH, n - pos);
  if (pos > 0 && m.mLen[pos - 1] > 1) {
    bestLen = m.mLen[pos - 1] - 1;
    bestDist = m.mDist[pos - 1];
  }
  // The walk goes deep only where the seed is short; a long seed is already near-optimal.
  const cap = bestLen >= 128 ? 8 : bestLen >= 32 ? 32 : CHAIN_MAX;
  let cand = m.head[hash3(data, pos)];
  let chain = 0;
  while (cand >= 0 && chain < cap) {
    const dist = pos - cand;
    if (dist <= 0) {
      cand = m.prev[cand];
      continue;
    }
    if (dist > MAX_DIST) break;
    chain++;
    if (nearLen === 0) {
      // No nearest match recorded yet: measure this candidate's true length, so the nearest
      // match is found even when it is shorter than the seeded longest match. The walk visits
      // nearest-first, so the first candidate that matches is the nearest match.
      let len = 0;
      while (len < maxLen && data[cand + len] === data[pos + len]) len++;
      if (len >= 3) {
        nearLen = len;
        nearDist = dist;
      }
      if (len > bestLen) {
        bestLen = len;
        bestDist = dist;
        if (len >= maxLen) break;
      }
    } else if (data[cand + bestLen] === data[pos + bestLen]) {
      let len = 0;
      while (len < maxLen && data[cand + len] === data[pos + len]) len++;
      if (len > bestLen) {
        bestLen = len;
        bestDist = dist;
        if (len >= maxLen) break;
      }
    }
    cand = m.prev[cand];
  }
  m.mLen[pos] = bestLen >= 3 ? bestLen : 0;
  m.mDist[pos] = bestLen >= 3 ? bestDist : 0;
  m.mLen2[pos] = nearLen >= 3 ? nearLen : 0;
  m.mDist2[pos] = nearLen >= 3 ? nearDist : 0;
  // Insert this position into the chains now, so later queries can match against it.
  const h = hash3(data, pos);
  m.prev[pos] = m.head[h];
  m.head[h] = pos;
  return m.mLen[pos];
}

// ---- Optimal parsing: dynamic programming over positions with the current Huffman costs ----
// At each position the options are a literal, or the precomputed best match at any of its length-code
// boundaries (the longest length in each length code up to the match, plus the match itself). Long
// matches (>= 96) take only their full length: truncating a very long match is never worth the search.
function optimalParse(data, m, litLen, distLen) {
  const n = data.length;
  const INF = 2000000000;
  const dp = new Int32Array(n + 1);
  dp.fill(INF);
  dp[0] = 0;
  const choice = new Int16Array(n + 1);
  // choiceDist[j] is the distance of the match that reaches j (0 for a literal). The parse tries
  // two matches per position — the longest and the nearest — so the backtrack must know which
  // distance was chosen, not just the length.
  const choiceDist = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    const base = dp[i];
    if (base === INF) continue;
    const lit = base + litLen[data[i]];
    if (lit < dp[i + 1]) {
      dp[i + 1] = lit;
      choice[i + 1] = 0;
      choiceDist[i + 1] = 0;
    }
    const L1 = matchAt(m, i);
    const L2 = m.mLen2[i];
    const D1 = m.mDist[i];
    const D2 = m.mDist2[i];
    // Two candidates: the longest match, then the nearest match if it is a different (nearer)
    // one. Each is tried at its length-code boundaries, priced with its own distance cost.
    for (let cand = 0; cand < 2; cand++) {
      const L = cand === 0 ? L1 : L2;
      const D = cand === 0 ? D1 : D2;
      if (L < 3) continue;
      if (cand === 1 && D === D1) continue;
      const dc = DIST_CODE[D];
      const dcost = distLen[dc] + DIST_EXTRA[dc];
      if (L >= 96) {
        const ci = LEN_CODE[L];
        const c = base + litLen[257 + ci] + LEN_EXTRA[ci] + dcost;
        if (c < dp[i + L]) {
          dp[i + L] = c;
          choice[i + L] = L;
          choiceDist[i + L] = D;
        }
      } else {
        let prevLen = -1;
        for (let ci = 0; ci < 29; ci++) {
          const lo = LEN_BASE[ci];
          if (lo > L) break;
          const hi = ci === 28 ? 258 : LEN_BASE[ci + 1] - 1;
          const len = hi < L ? hi : L;
          if (len === prevLen) continue;
          prevLen = len;
          const c = base + litLen[257 + ci] + LEN_EXTRA[ci] + dcost;
          if (c < dp[i + len]) {
            dp[i + len] = c;
            choice[i + len] = len;
            choiceDist[i + len] = D;
          }
        }
      }
    }
  }
  // Backtrack from the end: choice[j] is how position j was reached (0 = literal, else match length).
  const kind = [];
  const val = [];
  const dist = [];
  const litFreq = new Int32Array(288);
  const distFreq = new Int32Array(32);
  let pos = n;
  while (pos > 0) {
    const len = choice[pos];
    if (len === 0) {
      pos--;
      kind.push(0);
      val.push(data[pos]);
      dist.push(0);
      litFreq[data[pos]]++;
    } else {
      const d = choiceDist[pos];
      pos -= len;
      kind.push(1);
      val.push(len);
      dist.push(d);
      litFreq[257 + LEN_CODE[len]]++;
      distFreq[DIST_CODE[d]]++;
    }
  }
  kind.reverse();
  val.reverse();
  dist.reverse();
  litFreq[256]++;
  return { kind, val, dist, litFreq, distFreq };
}

// Every byte the data holds and every distance code the match finder can produce must have a code
// length, or the parse would price a symbol it cannot emit at zero. Force a frequency of 1.
function forcePresence(litFreq, distFreq, data, m) {
  const present = new Uint8Array(256);
  for (let i = 0; i < data.length; i++) present[data[i]] = 1;
  for (let b = 0; b < 256; b++) if (present[b] && litFreq[b] === 0) litFreq[b] = 1;
  if (litFreq[256] === 0) litFreq[256] = 1;
  const dcodes = new Uint8Array(30);
  for (let i = 0; i < m.mDist.length; i++) {
    const d = m.mDist[i];
    if (d > 0) dcodes[DIST_CODE[d]] = 1;
    const d2 = m.mDist2[i];
    if (d2 > 0) dcodes[DIST_CODE[d2]] = 1;
  }
  for (let c = 0; c < 30; c++) if (dcodes[c] && distFreq[c] === 0) distFreq[c] = 1;
}

// ---- DEFLATE block encoding: dynamic vs fixed Huffman, per block ----
// The order the dynamic header writes the code-length code's lengths in.
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
// Input bytes per DEFLATE block: each block gets its own Huffman codes.
const BLOCK_TARGET = 131072;

// Run-length encode a code-length array (lengths[0..count)) into [symbol, extra] pairs, using the
// repeat codes 16 (repeat the previous length 3-6 times), 17 (3-10 zeroes) and 18 (11-138 zeroes).
function rleLengths(lengths, count) {
  const out = [];
  let i = 0;
  while (i < count) {
    const v = lengths[i];
    let run = 1;
    while (i + run < count && lengths[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) {
        const take = Math.min(r, 138);
        out.push([18, take - 11]);
        r -= take;
      }
      if (r >= 3) {
        out.push([17, r - 3]);
        r = 0;
      }
      while (r-- > 0) out.push([0, 0]);
    } else {
      out.push([v, 0]);
      let r = run - 1;
      while (r >= 3) {
        const take = Math.min(r, 6);
        out.push([16, take - 3]);
        r -= take;
      }
      while (r-- > 0) out.push([v, 0]);
    }
    i += run;
  }
  return out;
}

// Emit one block of tokens (tokens[from..to)) into the bit writer; isLast marks the final block.
function emitBlock(bw, tokens, from, to, isLast) {
  const litFreq = new Int32Array(288);
  const distFreq = new Int32Array(32);
  let hasMatch = false;
  for (let t = from; t < to; t++) {
    if (tokens.kind[t] === 0) {
      litFreq[tokens.val[t]]++;
    } else {
      hasMatch = true;
      litFreq[257 + LEN_CODE[tokens.val[t]]]++;
      distFreq[DIST_CODE[tokens.dist[t]]]++;
    }
  }
  litFreq[256]++;
  // The fixed-Huffman bit cost of this block.
  let fixedBits = 3 + FIXED_LIT.lens[256];
  for (let t = from; t < to; t++) {
    if (tokens.kind[t] === 0) {
      fixedBits += FIXED_LIT.lens[tokens.val[t]];
    } else {
      const lc = LEN_CODE[tokens.val[t]];
      const dc = DIST_CODE[tokens.dist[t]];
      fixedBits += FIXED_LIT.lens[257 + lc] + LEN_EXTRA[lc] + 5 + DIST_EXTRA[dc];
    }
  }
  let useFixed = !hasMatch;
  let litLen = null;
  let distLen = null;
  let litCodes = null;
  let distCodes = null;
  let hlit = 0;
  let hdist = 0;
  let hclen = 0;
  let rle = null;
  let clLen = null;
  let clCodes = null;
  if (hasMatch) {
    litLen = buildLengths(litFreq, 15);
    distLen = buildLengths(distFreq, 15);
    litCodes = canonicalCodes(litLen);
    distCodes = canonicalCodes(distLen);
    hlit = 288;
    while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
    hdist = 32;
    while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
    const all = new Uint8Array(hlit + hdist);
    all.set(litLen.subarray(0, hlit), 0);
    all.set(distLen.subarray(0, hdist), hlit);
    rle = rleLengths(all, hlit + hdist);
    const clFreq = new Int32Array(19);
    for (const [s] of rle) clFreq[s]++;
    let distinct = 0;
    for (let s = 0; s < 19; s++) if (clFreq[s] > 0) distinct++;
    if (distinct <= 1) {
      useFixed = true;
    } else {
      clLen = buildLengths(clFreq, 7);
      clCodes = canonicalCodes(clLen);
      hclen = 4;
      for (let i = 0; i < 19; i++) if (clLen[CL_ORDER[i]] > 0) hclen = i + 1;
      if (hclen < 4) hclen = 4;
      let dynBits = 3 + 5 + 5 + 4 + hclen * 3 + litLen[256];
      for (const [s] of rle) dynBits += clLen[s];
      for (let t = from; t < to; t++) {
        if (tokens.kind[t] === 0) {
          dynBits += litLen[tokens.val[t]];
        } else {
          const lc = LEN_CODE[tokens.val[t]];
          const dc = DIST_CODE[tokens.dist[t]];
          dynBits += litLen[257 + lc] + LEN_EXTRA[lc] + distLen[dc] + DIST_EXTRA[dc];
        }
      }
      useFixed = dynBits >= fixedBits;
    }
  }
  // If the dynamic lengths are not a complete code, the decoder rejects the block. Fall back to
  // fixed Huffman for this block instead of emitting an invalid dynamic header.
  if (hasMatch && !useFixed) {
    if (!codeValid(litLen, 15) || !codeValid(distLen, 15) || !codeValid(clLen, 7)) useFixed = true;
  }
  if (useFixed) {
    bw.put(isLast ? 1 : 0, 1);
    bw.put(1, 2);
    for (let t = from; t < to; t++) {
      if (tokens.kind[t] === 0) {
        bw.put(FIXED_LIT.codes[tokens.val[t]], FIXED_LIT.lens[tokens.val[t]]);
      } else {
        const lc = LEN_CODE[tokens.val[t]];
        const dc = DIST_CODE[tokens.dist[t]];
        bw.put(FIXED_LIT.codes[257 + lc], FIXED_LIT.lens[257 + lc]);
        bw.put(tokens.val[t] - LEN_BASE[lc], LEN_EXTRA[lc]);
        bw.put(FIXED_DIST.codes[dc], 5);
        bw.put(tokens.dist[t] - DIST_BASE[dc], DIST_EXTRA[dc]);
      }
    }
    bw.put(FIXED_LIT.codes[256], FIXED_LIT.lens[256]);
    return;
  }
  bw.put(isLast ? 1 : 0, 1);
  bw.put(2, 2);
  bw.put(hlit - 257, 5);
  bw.put(hdist - 1, 5);
  bw.put(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) bw.put(clLen[CL_ORDER[i]], 3);
  for (const [s, extra] of rle) {
    bw.put(clCodes[s], clLen[s]);
    if (s === 16) bw.put(extra, 2);
    else if (s === 17) bw.put(extra, 3);
    else if (s === 18) bw.put(extra, 7);
  }
  for (let t = from; t < to; t++) {
    if (tokens.kind[t] === 0) {
      bw.put(litCodes[tokens.val[t]], litLen[tokens.val[t]]);
    } else {
      const lc = LEN_CODE[tokens.val[t]];
      const dc = DIST_CODE[tokens.dist[t]];
      bw.put(litCodes[257 + lc], litLen[257 + lc]);
      bw.put(tokens.val[t] - LEN_BASE[lc], LEN_EXTRA[lc]);
      bw.put(distCodes[dc], distLen[dc]);
      bw.put(tokens.dist[t] - DIST_BASE[dc], DIST_EXTRA[dc]);
    }
  }
  bw.put(litCodes[256], litLen[256]);
}

// The whole token stream as one zlib stream: split into blocks by input position, each block dynamic
// or fixed by exact bit cost, wrapped in a zlib header and Adler-32. `target` is the input bytes
// per block; callers try a few targets and keep the smallest stream.
function encodeZlib(data, tokens, target) {
  const ranges = [];
  let start = 0;
  let acc = 0;
  for (let t = 0; t < tokens.kind.length; t++) {
    acc += tokens.kind[t] === 0 ? 1 : tokens.val[t];
    if (acc >= target) {
      ranges.push([start, t + 1]);
      start = t + 1;
      acc = 0;
    }
  }
  if (start < tokens.kind.length) ranges.push([start, tokens.kind.length]);
  const bw = new BitWriter();
  for (let b = 0; b < ranges.length; b++) {
    emitBlock(bw, tokens, ranges[b][0], ranges[b][1], b === ranges.length - 1);
  }
  const body = bw.bytes();
  const out = new Uint8Array(2 + body.length + 4);
  out[0] = 0x78;
  out[1] = 0xda;
  out.set(body, 2);
  new DataView(out.buffer).setUint32(2 + body.length, adler32(data));
  return out;
}

// The own optimal-parsing DEFLATE of filtered data: dynamic-programming parse, then cost
// refinement. The first pass prices symbols with the fixed Huffman lengths (an unbiased cost
// model, so no earlier tokenisation can poison it); later passes rebuild the lengths from the
// parse's own symbol frequencies. Then block encoding.
function optimalDeflate(data) {
  const m = makeMatcher(data);
  let litLen = FIXED_LIT.lens;
  let distLen = FIXED_DIST.lens;
  let tokens = null;
  for (let pass = 0; pass < 3; pass++) {
    const parsed = optimalParse(data, m, litLen, distLen);
    forcePresence(parsed.litFreq, parsed.distFreq, data, m);
    litLen = buildLengths(parsed.litFreq, 15);
    distLen = buildLengths(parsed.distFreq, 15);
    tokens = parsed;
  }
  // Block-size search: the token stream is fixed, but the block split changes the per-block
  // Huffman tables. Try a few splits and keep the smallest stream; 128 KiB is always among them,
  // so this can only improve on the single-target encoding. encodeZlib is cheap next to the parse.
  let best = null;
  for (const target of [65536, BLOCK_TARGET, 262144, 1 << 30]) {
    const s = encodeZlib(data, tokens, target);
    if (best === null || s.length < best.length) best = s;
  }
  return best;
}

// ---- Per-image compression: screen, then keep the smallest of the candidate streams ----
// Candidates for the screened winner's filtered data: zlib level 6 (the screen's own stream),
// zlib level 9 with the default and filtered strategies, and the own optimal-parsing DEFLATE.
// The smallest stream wins; the report fields say which one did.
function compressImage(rgba, width, height) {
  const winner = screen(rgba, width, height);
  const data = winner.data;
  const form = winner.form;
  let bestStream = winner.zlib;
  let bestLen = winner.zlib.length;
  let bestName = 'zlib-6';
  const z9 = deflateSync(data, { level: 9, memLevel: 9 });
  if (z9.length < bestLen) {
    bestStream = new Uint8Array(z9.buffer, z9.byteOffset, z9.length);
    bestLen = z9.length;
    bestName = 'zlib-9';
  }
  const z9f = deflateSync(data, { level: 9, memLevel: 9, strategy: zlibConstants.Z_FILTERED });
  if (z9f.length < bestLen) {
    bestStream = new Uint8Array(z9f.buffer, z9f.byteOffset, z9f.length);
    bestLen = z9f.length;
    bestName = 'zlib-9-filtered';
  }
  let ownLen = -1;
  try {
    const own = optimalDeflate(data);
    ownLen = own.length;
    if (own.length < bestLen) {
      bestStream = own;
      bestLen = own.length;
      bestName = 'optimal';
    }
  } catch {
    ownLen = -1;
  }
  return {
    form,
    data,
    stream: bestStream,
    winner: bestName,
    z6Len: winner.zlib.length,
    z9Len: z9.length,
    z9fLen: z9f.length,
    ownLen,
    choice: winner.choice,
  };
}

function sameRgba(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

// ---- Main: one run answers every instance in the input directory ----
const stats = [];
for (const id of readdirSync(I).sort()) {
  const inPath = join(I, id, 'image.png');
  const input = new Uint8Array(readFileSync(inPath));
  const decoded = decodePng(input);
  const outDir = join(O, id);
  mkdirSync(outDir, { recursive: true });
  const outPath = join(outDir, 'image.png');
  if (!decoded.ok) {
    // Unreadable input: copy it through unchanged so the instance is at least answered.
    writeFileSync(outPath, input);
    stats.push({ id, ok: false, why: decoded.why });
    continue;
  }
  let png = null;
  let report = null;
  try {
    const c = compressImage(decoded.rgba, decoded.width, decoded.height);
    report = c;
    png = pngOfForm(decoded.width, decoded.height, c.form, c.stream);
    const check = decodePng(png);
    if (!check.ok || !sameRgba(check.rgba, decoded.rgba)) throw new Error('self-check failed');
  } catch {
    png = null;
  }
  if (png === null && report !== null) {
    // Second try, plain and safe: zlib level 9's stream of the screened form, verified the same way.
    try {
      const z9 = deflateSync(report.data, { level: 9, memLevel: 9 });
      const z9stream = new Uint8Array(z9.buffer, z9.byteOffset, z9.length);
      const cand = pngOfForm(decoded.width, decoded.height, report.form, z9stream);
      const check = decodePng(cand);
      if (check.ok && sameRgba(check.rgba, decoded.rgba)) {
        png = cand;
        report.winner = 'zlib-9-fallback';
        report.z9Len = z9.length;
      }
    } catch {
      png = null;
    }
  }
  if (png === null) {
    // Last resort: the input file itself, a stored PNG of the exact image.
    writeFileSync(outPath, input);
    stats.push({ id, ok: false, why: 'all encodings failed self-check', bytes: input.length });
    continue;
  }
  writeFileSync(outPath, png);
  stats.push({
    id,
    ok: true,
    bytes: png.length,
    colourType: report.form.colourType,
    choice: String(report.choice),
    winner: report.winner,
    z6: report.z6Len,
    z9: report.z9Len,
    z9f: report.z9fLen,
    own: report.ownLen,
  });
}
