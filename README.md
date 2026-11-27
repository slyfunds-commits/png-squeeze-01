# PNG Squeeze — Squeeze screenshots into the smallest PNG

[![make.fun](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/slyfunds-commits/png-squeeze-01/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/slyfunds-commits/png-squeeze-01/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)

Entry for the [make.fun bounty "Squeeze screenshots into the smallest PNG, 27 November 2026"](https://make.fun/bounty/png-squeeze-01-run-20261127).

## What it does

One program (`main.ts`, Node 22, builtins only) answers 8 drawn 1280×720 RGBA screenshots in a single run: it reads `/input/<id>/image.png`, writes the same image losslessly as a PNG in as few bytes as it can to `/output/<id>/image.png`, creating each output directory itself. Every pixel's R, G, B **and alpha** decode exactly, a fully transparent pixel's colour too.

## How it works

1. **Colour-type + palette reduction.** Each image is analysed once: opaque? grey? ≤256 distinct colours? The forms tried are RGBA, grey, palette (three orderings: by count, by luminance, by first appearance, transparent entries first), and the transparent-key trick (an opaque colour that stands in for transparent, via a `tRNS` chunk, so a palette image can drop its alpha channel).
2. **Per-row filter search.** For each form: fixed filters 0 (None), 1 (Sub), 2 (Up), 4 (Paeth), plus the `minsum`, `pairs`, and `brute` per-row heuristics (brute compresses each row under all five filters with zlib level 4 after the 32 KiB written before it, and keeps the smallest). Each choice is weighed by zlib level 6; the best wins.
3. **Optimal-parsing DEFLATE in pure JS.** A hash-chain LZ77 match finder (3-byte rolling hash) returns two candidates per position — the longest match and the nearest match (Zopfli's sublen idea: a short near match often beats a long far one) — and a forward dynamic-programming optimal parse prices both at their length-code boundaries with an entropy cost model, refined over 3 passes with rebuilt Huffman statistics. Blocks are split at 64 KiB / 128 KiB / 256 KiB / whole-stream, and the smallest encoding wins; each block picks dynamic or fixed Huffman by exact bit cost. A wrong pixel is impossible by construction: every output is self-checked by inflating it and byte-comparing the RGBA against the input, falling back to the scale-equivalent output on any mismatch.
4. **Multi-candidate selection.** For the winning filtered data, the own optimal-parsing stream competes against Node zlib level 9 (default and filtered strategies); the smallest stream wins.

## Measured results (practice set, kit scorer, 1 CPU via `taskset -c 0`)

| instance | theme | bytes | points |
|----------|-------|-------|--------|
| i001 | flat | 12,316 | 727.23 |
| i002 | rich | 50,665 | 719.91 |
| i003 | alpha | 99,160 | 720.62 |
| i004 | grey | 99,555 | 732.81 |
| i005 | flat | 16,553 | 742.22 |
| i006 | rich | 171,443 | 716.50 |
| i007 | alpha | 60,890 | 701.87 |
| i008 | grey | 24,392 | 726.72 |

**Practice total: 723,485** (house baseline 420,399; scale-par 666,667). Wall time 43.9 s under `taskset -c 0` (grader wall 60 s). All 8 instances pass the kit checker pixel-exact.

Two measured fixes worth noting: the match finder's seed must not be extended to full length (extending it locked in far matches, hid nearer ones, and cost ~3.5× the parse time), and a Huffman length set must be a complete code (Kraft sum exactly 1) or the decoder rejects the block — a block whose dynamic lengths fail that check falls back to fixed Huffman.

## Run

```sh
node main.ts
```

Reads `MAKEFUN_INPUT_DIR` (default `/input`) and `MAKEFUN_OUTPUT_DIR` (default `/output`). Deterministic: no clock, no randomness — two runs are byte-identical. Node 22 only, builtins only (`node:fs`, `node:path`, `node:zlib`).

Referral: https://make.fun/r/t2zg4r38
