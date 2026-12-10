# Alignment: does over-alignment buy anything measurable?

`bash bench/align/run.sh` on 2026-11-05 with `QUIET=4`, `weir` and std at 71793b61 (this branch
adds only `bench/align/` and `docs/proposed-alignbench.md`; after the run the three `.weir`
programs were put through `weir fmt` and `hashmap.weir` lost an unused `use`), `target/release/weir`,
clang 23.1.4 for the Weir programs' IR and runtime and for the C references (`-O2`), glibc 2.44
`malloc`, perf 7.3.1, Linux 7.3.1, `performance` governor, transparent huge pages `always`. AMD
Ryzen 9 5950X: Zen 3, two CCDs of eight cores (CPUs 0–7 and 8–15; no run used the SMT siblings
16–31), a 32 KiB L1d and 512 KiB L2 per core, 32 MiB of L3 per CCD, 64-byte lines, AVX2, no
AVX-512. The machine was shared with agents building and testing in parallel: every table is
printed between two `uptime` lines, and with `QUIET=4` each round of runs waited (at most ten
minutes) for the one-minute load average to fall below 4 before it started; the load still rose
inside rounds (one-minute load 4.2 and 10.6 at the two ends of the lockfree tables).

The question, from the alignment round: Weir promises `alloc(l)` a block aligned to `l.align`
while the built-in allocators hand out 8- or 16-aligned blocks and native code clamps alignment
to 8. Before anything is over-aligned, does over-alignment (64 or 128 bytes) move any number of a
Weir program on this machine, and by how much? Two places it could: false sharing between
threads' records (`std::lockfree`), and SIMD loads that cross a 64-byte line (`Simd<u8, N>`,
`std::map`'s tag groups).

## Method

- Every configuration runs RUNS (5) times, interleaved: each round runs every configuration once,
  so drift in the machine's load falls on all of them alike. Tables give the median, then the
  minimum and maximum in brackets. Threads are pinned with `taskset` to the CPUs named per row
  (one thread per core, none on an SMT sibling); single-threaded kernels run on CPU 2.
- Weir programs are built with `weir build -O` (the AVX2 rows with `--target-cpu native`) from a
  copy whose `const` lines `run.py` rewrites per row, as bench/retire/run.sh does. Each times
  itself: the handler that runs it reads the device's `CLOCK_MONOTONIC` (`sys_run(op_now())`)
  before and after the measured part and answers the difference, so set-up (filling a buffer,
  prefilling a map) is outside the times. Each prints a checksum, which the script checks
  (equal across variants of a row; for SIMD equal to the C twin's).
- Pointer addresses are read with `ptr_align_offset(p, 2^47)` (the bytes to the next multiple of
  2^47, so the address is 2^47 minus it) and printed digit by digit through `event`.
- Nothing can ask Weir's allocators for a 64-aligned block today (arena alignment is broken), so
  every placement here is made by hand: over-allocate, then start the object
  `ptr_align_offset(base, A)` bytes in, as C did before `aligned_alloc` and as Rust's
  `Layout::align_to`/`pad_to_align` describe the result ([Layout][layout]); padding without
  alignment is fields of `[u8; N]`.
- `perf c2c` cannot attribute cache-to-cache transfers on this CPU: its manual says "perf c2c is
  not supported on Zen3 cpus" ([perf-c2c(1)][c2c]); `perf c2c record` on the 16-thread pin
  program took 46,087 IBS samples and reported 0 HITMs, 28,650 of them "Unable to parse data
  source". The lockfree tables use Zen 3's fill-source counters instead:
  `ls_any_fills_from_sys.int_cache` (a fill from L3 or another core's L2 in the same CCX) and
  `ls_any_fills_from_sys.ext_cache_local` (from the other CCD's caches), with `cycles:u`.
- Bytes per cycle for the SIMD kernels are bytes per nanosecond (the program's own timer)
  divided by the core clock over the run, `perf stat`'s `cycles` over its `task-clock`
  .

What the programs are:

- `lockfree.weir`: std/lockfree.weir's map core copied whole with `u64` keys and values, nodes
  left to the process end, driven by THREADS `par` branches each doing OPS operations (weak
  scaling: per-op time stays flat when nothing is shared). MODE 0 pins and unpins with an empty
  callback; 1 pins and `get`s one of 65,536 prefilled keys (1,048,576 buckets: 8 MiB, past L2);
  2 pins and inserts a fresh key; 3 pins, inserts and removes a fresh key and every 64 ops
  `collect`s, so `limbo` is written on every op. Variants: `std` (records as std allocates them:
  `alloc_raw::<LfmPin>(1)` from the root heap); `pad64` (a 64-byte block per record, the record
  at its start, not aligned); `al64`, `al128` (the record alone on a 64-byte line, a 128-byte
  pair); `slab16` (records consecutive in one block, four to a line, as a bump allocator, an
  arena or bumpalo ([bumpalo][bumpalo]), places small blocks); `slab-al64`, `slab-al128` (the slab
  at 64- or 128-byte strides, aligned); `hdr64`, `hdr128` (56 or 120 bytes of padding before
  `epoch`, `pins` and `limbo` and after `limbo`, so each is 64 or 128 bytes from its neighbour,
  not aligned); `al64+hdr64`; and, for MODE 3, `limbo64` (only `limbo` padded off) and `reads64`
  (only `buckets`/`mask` padded off the three). The header is a heap block, as a `Box` or `Arc`
  holding the map would be; its first 40 bytes are std's `LockFreeMap`.
- `falseshare.c`: THREADS threads, each pinned, each adding 1 to its own 8-byte counter in an
  array of `struct c8` (eight to a line), `alignas(64)` or `alignas(128)` structs (C11
  `alignas`; crossbeam's `CachePadded` is `repr(align(128))` on x86-64 ([crossbeam][cp]), Zig's
  `std.atomic.cache_line` is 128 there ([zig][zigcl]), both for Intel's spatial prefetcher, which
  since Sandy Bridge "pulls in pairs of 64-byte cache lines at a time" (Zig's comment, citing
  Intel's optimization manual ([Intel][intel])).
  `atomic` is a relaxed `atomic_fetch_add` (`lock xadd`), `store` a relaxed load and store.
  `spread` asks the same of lines that miss: each thread owns 2 MiB of lines (four times its L2)
  and increments one at random per iteration, the threads' lines interleaved in aligned granules
  of 64, 128, 256 or 4096 bytes, or one contiguous block each.
- `simd.weir` and `simd.c`: four `Simd<u8, N>` loads an iteration into four accumulators, over
  SIZE bytes from OFF bytes past a 64-aligned address (16 and 32 lanes; `_mm_loadu_si128` and
  `_mm256_loadu_si256` in C). Kernel 0 adds lane-wise (`+%`, `paddb`); kernel 1 compares with a
  tag and ORs the match masks (`simd_eq`, `to_bits`: `pcmpeqb`, `pmovmskb`), std::map's probe
  without its branch. Each load loop compiles to plain `movdqu`/`vpaddb` from memory with no
  bounds test (the facts prove each load).
- `hashmap.weir`: bench/kernels/hash_map's kernel (`std::map::HashMap<u64, u64>`, 700,000 LCG
  keys into a map growing from empty, 6 rounds), each round then looking up its 700,000 keys and
  700,000 absent ones, under an allocator handler `Shift` that over-allocates every block by 256
  bytes and places the tag buffer (the only alignment-1 block) TAG_OFF bytes past a 64-aligned
  address; every other block, and the tag buffer at TAG_OFF 64, keeps `malloc`'s offset in its
  line. Std's map itself, unchanged, is what runs.

## Probe: where the blocks are today

16 `par` branches each pinned at once (`PROBE 1`), then every record's address:

| records | line bytes | records | records sharing a line with another record | records on a line of the header's hot words | address mod line bytes, list order |
|---|---|---|---|---|---|
| std's placement (heap records) | 64 | 16 | 0 | 0 | 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 16 |
| std's placement (heap records) | 128 | 16 | 0 | 1 | 0, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0, 0, 80 |
| std's placement (heap records) | header |  |  |  | 56 bytes at 16 mod 64 (`epoch`, `pins`, `limbo` at 32 to 55) |
| slab16 (consecutive records) | 64 | 16 | 15 | 0 | 0, 48, 32, 16, 0, 48, 32, 16, 0, 48, 32, 16, 0, 48, 32, 16 |
| slab16 (consecutive records) | 128 | 16 | 16 | 3 | 64, 48, 32, 16, 0, 112, 96, 80, 64, 48, 32, 16, 0, 112, 96, 80 |
| slab16 (consecutive records) | header |  |  |  | 56 bytes at 16 mod 64 (`epoch`, `pins`, `limbo` at 32 to 55) |

std::map's tag buffers over one growing round (`malloc`, TAG_OFF 64), address mod 64, in allocation order: 16, 16, 16, 48, 0, 0, 0, 16, 16, 32, 48, 0, 16, 32, 48, 0, 16, 32

- **Pin records, as std allocates them, never share a line.** glibc gives each thread its own
  malloc arena (up to `glibc.malloc.arena_max`, by default eight per core ([glibc][glibc])):
  every `par` branch's record is the first small block of its thread's arena, at the same offset
  in each (0 mod 64), the arenas in 64 MiB steps. The one record
  from the main thread's arena (the prefill's, which branch 0 reuses) sits in the 128-byte pair
  of the header's hot words (the bench's header is a heap block; std's in a caller's frame has
  other neighbours). So padding std's records has nothing to separate under glibc; mimalloc's
  and jemalloc's per-thread heaps and caches would place them similarly [INFERENCE: not run].
- **Records packed by a bump allocator do share lines**: `slab16` puts four on a line, the case
  padding is for.
- **std::map's tag buffers are 16-aligned** (`malloc`'s 16 on x86-64), so every aligned
  sixteen-tag group (decision 3866) lies within one line; the native arena's 8-byte rounding
  could put them at 8 mod 16, where one group in four would cross a line.

## (a) False sharing

### The hardware's own cost (C)

Load: `uptime` 18:16:27 up 1 day,  7:32,  3 users,  load average: 47.63, 24.26, 15.76

`atomic` increments, ns per increment (median thread), 5 runs:

| threads | `struct c8` | `struct c64` | `struct c128` |
|---|---|---|---|
| 1 | 5.48 [1.48–6.27] | 1.58 [1.50–1.60] | 1.59 [1.54–1.64] |
| 2 same CCD | 19.71 [18.94–20.11] | 1.60 [1.54–1.64] | 1.59 [1.57–1.97] |
| 2 cross CCD | 9.58 [9.52–10.19] | 1.64 [1.63–1.65] | 1.64 [1.61–1.64] |
| 4 same CCD | 37.76 [37.59–37.90] | 1.57 [1.54–1.60] | 1.59 [1.56–1.61] |
| 4 cross CCD | 44.54 [44.42–46.45] | 1.61 [1.57–1.67] | 1.63 [1.58–1.64] |
| 8 same CCD | 73.20 [72.74–76.05] | 1.56 [1.46–1.59] | 1.59 [1.55–1.61] |
| 8 cross CCD | 90.64 [87.25–90.80] | 1.59 [1.57–1.64] | 1.62 [1.59–1.65] |
| 16 both CCDs | 75.90 [75.51–76.07] | 1.57 [1.49–1.61] | 1.60 [1.59–1.63] |

`store` increments, ns per increment (median thread), 5 runs:

| threads | `struct c8` | `struct c64` | `struct c128` |
|---|---|---|---|
| 1 | 0.21 [0.21–0.22] | 0.21 [0.21–0.22] | 0.21 [0.21–0.25] |
| 2 same CCD | 9.45 [0.67–10.11] | 0.21 [0.21–0.23] | 0.22 [0.21–0.25] |
| 2 cross CCD | 6.71 [6.03–7.79] | 0.22 [0.22–0.25] | 0.22 [0.22–0.25] |
| 4 same CCD | 24.11 [19.35–27.34] | 0.21 [0.21–0.24] | 0.23 [0.21–0.25] |
| 4 cross CCD | 23.70 [22.47–30.10] | 0.22 [0.22–0.24] | 0.22 [0.22–0.25] |
| 8 same CCD | 49.38 [42.84–53.93] | 0.22 [0.21–0.26] | 0.22 [0.21–0.26] |
| 8 cross CCD | 59.76 [48.87–63.34] | 0.22 [0.22–0.26] | 0.22 [0.22–0.26] |
| 16 both CCDs | 49.11 [46.63–53.57] | 0.22 [0.22–0.26] | 0.22 [0.22–0.24] |

`spread`: random plain increments over 2 MiB of 64-byte lines per thread (four times its L2), ns per increment (median thread), 5 runs; the threads' lines interleaved in aligned granules of 64, 128, 256 or 4096 bytes, or one contiguous block each ("contiguous"):

| threads | granule 64 | granule 128 | granule 256 | granule 4096 | contiguous |
|---|---|---|---|---|---|
| 1 | 2.27 [2.26–2.71] | 2.28 [2.28–2.35] | 2.29 [2.28–2.30] | 2.29 [2.27–2.33] | 2.29 [2.26–2.92] |
| 2 same CCD | 2.76 [2.75–3.49] | 2.60 [2.60–2.74] | 2.48 [2.47–2.53] | 2.21 [2.19–2.40] | 2.28 [2.26–2.46] |
| 2 cross CCD | 9.23 [9.21–12.79] | 7.47 [7.43–8.04] | 5.45 [5.42–5.60] | 2.44 [2.43–2.50] | 2.32 [2.31–2.35] |
| 4 same CCD | 2.53 [2.53–2.75] | 2.45 [2.45–2.52] | 2.45 [2.40–2.50] | 2.21 [2.19–2.22] | 2.16 [2.14–2.27] |
| 4 cross CCD | 4.19 [4.17–4.40] | 4.06 [4.05–4.12] | 3.81 [3.79–3.83] | 2.46 [2.44–2.50] | 2.16 [2.15–2.21] |
| 8 same CCD | 2.45 [2.39–2.97] | 2.56 [2.55–2.62] | 2.55 [2.52–2.56] | 2.35 [2.28–2.35] | 2.22 [2.19–2.27] |
| 8 cross CCD | 2.55 [2.54–3.11] | 2.56 [2.55–2.61] | 2.53 [2.53–2.54] | 2.29 [2.23–2.33] | 2.25 [2.22–2.28] |
| 16 both CCDs | 2.68 [2.65–3.12] | 2.81 [2.74–2.87] | 2.81 [2.73–2.82] | 2.67 [2.55–2.73] | 2.46 [2.39–2.58] |

Load: `uptime` 18:20:17 up 1 day,  7:36,  3 users,  load average: 4.16, 12.89, 12.99

- **False sharing is expensive and 64-byte separation removes all of it.** Two to sixteen
  threads incrementing counters eight bytes apart pay 9.6–90.6 ns per `lock xadd` (1.6 ns
  alone) and 6.7–59.8 ns per plain store (0.21 alone); at `alignas(64)` every count and
  placement is back to 1.56–1.64 ns and 0.21–0.23 ns.
- **128 buys nothing over 64 for lines that stay in L1**: `alignas(128)` is within 0.04 ns of
  `alignas(64)` in every row, same CCD and across CCDs.
- **For lines that miss it is not 128 either.** Interleaving threads' written lines costs
  little within a CCD (at most 2.76 against 2.28 ns, 21%, at two threads with 64-byte
  granules, and 2.21–2.60 ns from 128 up) but across CCDs it costs up to 4×: two threads on
  different CCDs pay 9.23 ns at 64-byte granules, 7.47 at 128, 5.45 at 256 and 2.44 at 4096,
  against 2.32 contiguous; four threads 4.19 / 4.06 / 3.81 / 2.46 against 2.16; eight and
  sixteen at most 15%. Pairing lines by 128 bytes recovers a quarter of the 64-byte cost; the
  interference reaches past 256 bytes, which fits AMD's prefetchers (the L1 region prefetcher
  fetching lines near a miss, the L2 stream and up/down prefetchers fetching the next or previous
  line ([AMD 56665 §2.12.1][amd])) rather than Intel's 128-byte pair [INFERENCE: the prefetchers
  were not disabled to show which].

### std::lockfree's map

Load: `uptime` 18:20:17 up 1 day,  7:36,  3 users,  load average: 4.16, 12.89, 12.99

#### MODE 0: pin and unpin, 2000000 ops per thread

Wall nanoseconds per op per thread (the `par` alone, `CLOCK_MONOTONIC`), 5 runs:

| threads | std | pad64 | al64 | al128 | hdr64 | hdr128 | al64+hdr64 | slab16 | slab-al64 | slab-al128 |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 1.7 [1.6–1.7] | 1.7 [1.7–1.7] | 1.7 [1.7–2.6] | 1.7 [1.7–4.9] | 1.7 [1.7–3.8] | 1.7 [1.7–5.1] | 1.7 [1.7–1.7] | 1.7 [1.7–1.7] | 1.7 [1.7–2.1] | 1.7 [1.7–1.7] |
| 2 same CCD | 28.1 [17.3–32.4] | 32.8 [27.4–33.2] | 9.2 [4.2–32.7] | 37.1 [7.1–38.0] | 32.3 [4.0–32.7] | 28.6 [4.2–29.2] | 37.2 [3.9–37.8] | 32.3 [29.3–35.1] | 30.3 [4.2–33.2] | 28.8 [3.4–33.1] |
| 2 cross CCD | 18.9 [17.2–20.7] | 20.7 [20.3–22.2] | 17.8 [9.1–21.6] | 16.8 [8.9–17.5] | 18.8 [8.1–22.2] | 20.0 [7.7–22.2] | 17.8 [17.2–19.7] | 22.3 [21.3–22.5] | 18.6 [17.5–20.9] | 18.2 [17.5–19.0] |
| 4 same CCD | 80.1 [72.8–89.4] | 80.6 [80.1–84.4] | 82.8 [13.4–85.0] | 80.7 [17.1–80.8] | 80.6 [14.8–83.0] | 80.5 [13.2–83.5] | 80.3 [79.8–89.5] | 85.9 [79.7–90.1] | 85.6 [82.3–86.8] | 86.9 [80.5–89.9] |
| 4 cross CCD | 104.8 [82.8–106.9] | 105.9 [105.6–107.4] | 100.7 [18.2–109.1] | 106.5 [17.7–106.9] | 105.5 [15.7–107.4] | 100.8 [54.1–106.6] | 105.1 [89.7–106.8] | 102.0 [101.2–102.5] | 96.6 [81.4–97.9] | 106.7 [79.6–107.3] |
| 8 same CCD | 231.0 [216.2–254.2] | 227.9 [223.8–253.6] | 225.8 [35.7–227.5] | 215.0 [37.9–223.0] | 220.2 [34.7–231.7] | 224.8 [217.6–226.1] | 223.8 [214.4–254.6] | 221.6 [61.4–223.4] | 221.4 [198.1–226.6] | 220.3 [216.8–226.6] |
| 8 cross CCD | 238.6 [231.6–244.3] | 243.2 [235.5–249.7] | 235.1 [34.1–260.5] | 232.2 [39.1–273.8] | 234.1 [35.4–285.9] | 261.3 [239.9–278.0] | 237.7 [235.2–242.2] | 259.9 [256.9–266.7] | 243.5 [234.5–249.2] | 231.9 [224.5–233.1] |
| 16 both CCDs | 613.5 [584.8–682.4] | 580.4 [557.3–687.6] | 566.1 [549.0–590.6] | 569.2 [407.8–663.8] | 583.2 [83.4–627.6] | 579.5 [564.2–684.3] | 562.1 [558.4–572.5] | 738.0 [711.9–774.5] | 548.4 [542.7–583.1] | 548.0 [544.4–553.2] |

Per op, whole process (`perf stat -e cycles:u,instructions:u,ls_any_fills_from_sys.int_cache:u,ls_any_fills_from_sys.ext_cache_local:u`; includes the prefill of 65536 keys), medians: user cycles / fills from another core's cache in the CCX / from the other CCX:

| threads | std | pad64 | al64 | al128 | hdr64 | hdr128 | al64+hdr64 | slab16 | slab-al64 | slab-al128 |
|---|---|---|---|---|---|---|---|---|---|---|
| 2 cross CCD | 89 / 0.02 / 0.13 | 97 / 0.02 / 0.14 | 82 / 0.02 / 0.11 | 77 / 0.02 / 0.10 | 86 / 0.02 / 0.11 | 92 / 0.02 / 0.13 | 85 / 0.02 / 0.10 | 103 / 0.02 / 0.14 | 86 / 0.01 / 0.12 | 84 / 0.02 / 0.11 |
| 4 same CCD | 347 / 2.33 / 0.00 | 377 / 2.50 / 0.00 | 379 / 2.49 / 0.00 | 378 / 2.50 / 0.00 | 276 / 1.86 / 0.00 | 291 / 1.37 / 0.00 | 375 / 2.49 / 0.00 | 395 / 2.55 / 0.00 | 369 / 2.35 / 0.00 | 402 / 2.76 / 0.00 |
| 4 cross CCD | 483 / 0.94 / 0.53 | 488 / 0.98 / 0.57 | 461 / 0.89 / 0.53 | 488 / 0.97 / 0.56 | 485 / 0.98 / 0.57 | 462 / 0.89 / 0.53 | 482 / 0.92 / 0.55 | 465 / 0.94 / 0.52 | 439 / 0.79 / 0.50 | 488 / 0.99 / 0.54 |
| 8 same CCD | 1044 / 4.54 / 0.00 | 1038 / 4.73 / 0.00 | 962 / 4.71 / 0.00 | 991 / 4.47 / 0.00 | 987 / 4.49 / 0.00 | 994 / 4.48 / 0.00 | 918 / 4.62 / 0.00 | 973 / 1.68 / 0.00 | 982 / 4.66 / 0.00 | 1012 / 4.66 / 0.00 |
| 8 cross CCD | 912 / 2.35 / 0.65 | 1065 / 2.44 / 0.70 | 951 / 2.24 / 0.65 | 1041 / 2.35 / 0.66 | 899 / 2.28 / 0.66 | 1051 / 2.14 / 0.64 | 1034 / 2.15 / 0.66 | 1130 / 1.21 / 0.25 | 1059 / 2.34 / 0.65 | 1024 / 2.25 / 0.62 |
| 16 both CCDs | 2737 / 3.75 / 0.81 | 2481 / 3.60 / 0.79 | 2528 / 3.77 / 0.69 | 2508 / 3.83 / 0.68 | 2601 / 3.60 / 0.80 | 2606 / 3.80 / 0.80 | 2485 / 3.61 / 0.69 | 3264 / 3.38 / 0.58 | 2426 / 3.83 / 0.63 | 2434 / 3.81 / 0.64 |

#### MODE 1: pin, get, 2000000 ops per thread

Wall nanoseconds per op per thread (the `par` alone, `CLOCK_MONOTONIC`), 5 runs:

| threads | std | pad64 | al64 | al128 | hdr64 | hdr128 | al64+hdr64 | slab16 | slab-al64 | slab-al128 |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 5.7 [5.6–88.7] | 6.4 [5.6–36.6] | 5.6 [5.5–6.4] | 5.7 [5.6–6.6] | 6.2 [5.7–15.7] | 5.7 [5.6–16.1] | 6.4 [5.7–6.5] | 6.0 [5.4–7.0] | 5.9 [5.4–6.2] | 5.8 [5.4–15.5] |
| 2 same CCD | 31.2 [29.7–37.9] | 31.1 [31.0–40.3] | 31.4 [31.2–32.2] | 31.4 [12.4–31.7] | 32.9 [32.0–39.8] | 31.1 [29.9–39.5] | 31.9 [12.6–32.3] | 36.6 [11.9–37.9] | 32.6 [11.8–32.8] | 34.8 [11.9–41.4] |
| 2 cross CCD | 30.3 [30.2–79.0] | 30.3 [30.1–62.9] | 30.1 [13.6–30.6] | 30.2 [30.1–30.5] | 30.2 [30.1–55.1] | 30.4 [30.4–32.5] | 30.1 [29.5–30.4] | 29.5 [13.0–30.0] | 28.8 [28.2–28.8] | 29.0 [28.6–34.9] |
| 4 same CCD | 92.2 [88.7–99.4] | 88.9 [84.5–100.8] | 87.7 [84.0–92.5] | 92.2 [74.4–94.6] | 95.8 [85.0–100.6] | 94.6 [82.0–96.6] | 84.5 [73.7–93.3] | 91.8 [87.5–94.9] | 95.4 [92.8–97.6] | 93.3 [75.3–98.4] |
| 4 cross CCD | 109.7 [108.4–143.7] | 108.8 [106.3–113.3] | 108.4 [88.4–109.5] | 91.4 [83.0–109.5] | 109.8 [86.3–137.5] | 112.1 [100.6–120.5] | 94.9 [85.2–113.1] | 110.9 [84.2–112.5] | 113.1 [99.3–113.4] | 117.0 [98.3–118.1] |
| 8 same CCD | 251.4 [240.2–259.2] | 256.7 [247.6–263.0] | 255.6 [241.3–262.3] | 254.5 [238.4–266.9] | 277.0 [252.7–292.6] | 257.3 [205.1–277.9] | 256.5 [238.9–267.4] | 243.7 [233.4–245.3] | 231.8 [225.1–236.7] | 232.8 [227.5–237.0] |
| 8 cross CCD | 343.5 [279.1–362.8] | 315.6 [299.9–329.5] | 324.6 [310.8–343.3] | 310.4 [302.1–319.4] | 307.2 [277.9–336.0] | 319.3 [299.9–333.3] | 320.3 [310.2–348.8] | 308.1 [293.6–315.3] | 302.8 [299.3–352.9] | 300.2 [295.2–305.2] |
| 16 both CCDs | 785.0 [720.6–833.9] | 734.4 [711.7–768.8] | 702.5 [623.4–722.6] | 725.8 [647.4–803.5] | 725.2 [642.8–752.0] | 783.5 [690.0–794.1] | 717.3 [694.7–742.1] | 829.1 [812.5–846.1] | 632.7 [628.7–703.3] | 630.9 [630.5–634.2] |

Per op, whole process (`perf stat -e cycles:u,instructions:u,ls_any_fills_from_sys.int_cache:u,ls_any_fills_from_sys.ext_cache_local:u`; includes the prefill of 65536 keys), medians: user cycles / fills from another core's cache in the CCX / from the other CCX:

| threads | std | pad64 | al64 | al128 | hdr64 | hdr128 | al64+hdr64 | slab16 | slab-al64 | slab-al128 |
|---|---|---|---|---|---|---|---|---|---|---|
| 2 cross CCD | 142 / 2.08 / 0.23 | 142 / 2.08 / 0.23 | 141 / 2.09 / 0.23 | 140 / 2.09 / 0.23 | 141 / 2.08 / 0.23 | 142 / 2.09 / 0.23 | 139 / 2.09 / 0.23 | 136 / 2.10 / 0.21 | 133 / 2.09 / 0.21 | 134 / 2.09 / 0.21 |
| 4 same CCD | 409 / 4.88 / 0.00 | 392 / 4.98 / 0.00 | 400 / 5.08 / 0.00 | 403 / 5.09 / 0.00 | 358 / 4.32 / 0.00 | 428 / 3.94 / 0.00 | 281 / 4.49 / 0.00 | 417 / 4.70 / 0.00 | 375 / 4.78 / 0.00 | 309 / 4.49 / 0.00 |
| 4 cross CCD | 489 / 2.96 / 0.56 | 489 / 3.15 / 0.57 | 487 / 3.15 / 0.57 | 272 / 3.06 / 0.28 | 426 / 3.04 / 0.59 | 498 / 2.97 / 0.41 | 285 / 3.12 / 0.30 | 492 / 3.10 / 0.55 | 502 / 3.04 / 0.58 | 536 / 3.20 / 0.64 |
| 8 same CCD | 1050 / 7.25 / 0.00 | 1130 / 7.26 / 0.00 | 991 / 7.28 / 0.00 | 1139 / 7.36 / 0.00 | 1157 / 6.88 / 0.00 | 1121 / 6.21 / 0.00 | 1097 / 7.25 / 0.00 | 1056 / 3.94 / 0.00 | 1002 / 6.85 / 0.00 | 1032 / 6.90 / 0.00 |
| 8 cross CCD | 1393 / 5.06 / 0.86 | 1352 / 5.26 / 0.86 | 1462 / 5.04 / 0.92 | 1192 / 5.20 / 0.87 | 1183 / 5.11 / 0.85 | 1168 / 4.94 / 0.83 | 1233 / 4.97 / 0.89 | 1173 / 4.39 / 0.52 | 1165 / 4.91 / 0.86 | 1343 / 4.98 / 0.81 |
| 16 both CCDs | 3275 / 6.51 / 1.09 | 3163 / 6.55 / 1.05 | 3103 / 6.63 / 0.92 | 3098 / 6.52 / 1.01 | 3111 / 6.59 / 1.12 | 3155 / 6.56 / 1.05 | 3028 / 6.44 / 1.01 | 3628 / 5.93 / 0.67 | 2785 / 6.36 / 0.79 | 2811 / 6.34 / 0.80 |

#### MODE 2: pin, insert, 500000 ops per thread

Wall nanoseconds per op per thread (the `par` alone, `CLOCK_MONOTONIC`), 5 runs:

| threads | std | pad64 | al64 | al128 | hdr64 | hdr128 | al64+hdr64 | slab16 | slab-al64 | slab-al128 |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 42.4 [36.2–49.7] | 38.4 [35.5–42.0] | 34.7 [34.0–44.6] | 36.1 [34.7–43.8] | 40.4 [35.7–45.6] | 35.4 [34.1–113.5] | 38.5 [34.3–111.0] | 36.6 [32.1–107.1] | 39.9 [34.7–66.4] | 39.4 [35.7–44.8] |
| 2 same CCD | 87.1 [85.8–165.7] | 87.7 [82.6–115.2] | 88.5 [84.1–101.5] | 96.7 [84.7–119.2] | 92.7 [82.9–103.1] | 120.9 [80.2–187.2] | 82.6 [80.6–195.0] | 97.2 [82.7–226.6] | 89.6 [82.0–225.9] | 94.6 [85.0–117.1] |
| 2 cross CCD | 186.3 [183.5–193.0] | 186.2 [184.6–188.7] | 186.4 [183.6–188.5] | 185.8 [184.1–186.5] | 184.8 [184.0–193.1] | 185.2 [183.5–293.3] | 187.5 [183.3–248.2] | 193.9 [189.3–233.0] | 187.5 [185.2–204.4] | 187.8 [186.9–195.6] |
| 4 same CCD | 215.9 [182.3–276.9] | 201.4 [193.1–219.2] | 204.2 [182.1–224.0] | 217.5 [178.5–242.8] | 217.2 [204.2–264.7] | 228.8 [180.6–403.6] | 204.5 [200.1–386.0] | 246.7 [208.4–330.9] | 205.1 [199.7–244.1] | 205.2 [194.1–231.6] |
| 4 cross CCD | 324.3 [320.7–364.5] | 336.8 [326.9–385.6] | 331.8 [329.4–365.6] | 348.8 [325.8–378.5] | 355.6 [326.9–374.1] | 329.6 [323.8–527.6] | 337.1 [322.5–426.9] | 353.0 [325.4–407.9] | 353.1 [331.0–433.3] | 349.1 [323.6–382.8] |
| 8 same CCD | 430.1 [402.6–517.4] | 432.3 [405.3–572.0] | 428.2 [392.4–446.2] | 477.8 [405.0–555.0] | 456.2 [427.1–561.9] | 523.5 [399.2–683.5] | 477.4 [425.2–563.3] | 533.0 [501.1–649.8] | 441.0 [430.0–546.9] | 474.7 [436.7–567.4] |
| 8 cross CCD | 643.0 [621.7–749.9] | 638.0 [602.8–742.8] | 632.0 [605.2–648.7] | 650.1 [608.0–765.9] | 701.6 [637.9–989.6] | 736.9 [614.3–953.0] | 745.0 [628.6–809.6] | 751.2 [644.0–776.8] | 641.7 [631.2–670.8] | 743.8 [613.3–759.1] |
| 16 both CCDs | 1157.4 [1119.9–1190.1] | 1174.3 [1142.6–1284.2] | 1183.2 [1114.2–1215.9] | 1217.9 [1157.7–1346.9] | 1270.4 [1121.3–1775.6] | 1259.2 [1134.5–1748.0] | 1182.6 [1162.5–1463.4] | 1537.3 [1440.1–1562.7] | 1201.5 [1173.0–1208.4] | 1297.7 [1184.2–1488.2] |

Per op, whole process (`perf stat -e cycles:u,instructions:u,ls_any_fills_from_sys.int_cache:u,ls_any_fills_from_sys.ext_cache_local:u`; includes the prefill of 65536 keys), medians: user cycles / fills from another core's cache in the CCX / from the other CCX:

| threads | std | pad64 | al64 | al128 | hdr64 | hdr128 | al64+hdr64 | slab16 | slab-al64 | slab-al128 |
|---|---|---|---|---|---|---|---|---|---|---|
| 2 cross CCD | 804 / 0.94 / 2.26 | 785 / 1.02 / 2.25 | 787 / 1.00 / 2.28 | 783 / 0.99 / 2.28 | 795 / 0.98 / 2.29 | 787 / 1.01 / 2.30 | 792 / 0.97 / 2.27 | 808 / 0.89 / 2.13 | 792 / 0.99 / 2.26 | 798 / 0.98 / 2.27 |
| 4 same CCD | 856 / 7.74 / 0.00 | 835 / 8.01 / 0.00 | 817 / 8.13 / 0.00 | 796 / 8.03 / 0.00 | 851 / 8.09 / 0.00 | 737 / 6.95 / 0.00 | 813 / 7.85 / 0.00 | 845 / 7.19 / 0.00 | 835 / 8.08 / 0.00 | 844 / 8.13 / 0.00 |
| 4 cross CCD | 1424 / 4.34 / 3.39 | 1427 / 4.27 / 3.38 | 1454 / 4.17 / 3.33 | 1401 / 4.08 / 3.32 | 1435 / 4.02 / 3.25 | 1424 / 4.33 / 3.39 | 1416 / 4.29 / 3.39 | 1458 / 4.08 / 3.08 | 1438 / 4.03 / 3.26 | 1413 / 4.18 / 3.34 |
| 8 same CCD | 1761 / 14.83 / 0.00 | 1793 / 14.98 / 0.00 | 1787 / 15.10 / 0.00 | 1691 / 14.97 / 0.00 | 1775 / 15.05 / 0.00 | 1615 / 14.10 / 0.00 | 1788 / 14.87 / 0.00 | 2121 / 12.36 / 0.00 | 1781 / 14.79 / 0.00 | 1705 / 14.32 / 0.00 |
| 8 cross CCD | 2637 / 8.39 / 4.16 | 2636 / 8.37 / 4.17 | 2682 / 8.57 / 4.15 | 2659 / 8.35 / 4.15 | 2627 / 8.44 / 4.06 | 2393 / 8.35 / 3.96 | 2481 / 8.42 / 3.66 | 2423 / 7.53 / 2.77 | 2654 / 8.44 / 4.21 | 2404 / 8.42 / 3.75 |
| 16 both CCDs | 4900 / 13.75 / 4.65 | 4896 / 13.72 / 4.63 | 4905 / 13.77 / 4.62 | 4913 / 13.69 / 4.62 | 4891 / 13.73 / 4.63 | 4846 / 13.56 / 4.62 | 4906 / 13.63 / 4.66 | 6057 / 11.80 / 3.17 | 4961 / 13.70 / 4.70 | 4809 / 13.45 / 4.48 |

#### MODE 3: pin, insert, remove; collect every 64, 500000 ops per thread

Wall nanoseconds per op per thread (the `par` alone, `CLOCK_MONOTONIC`), 5 runs:

| threads | std | pad64 | al64 | al128 | hdr64 | hdr128 | al64+hdr64 | slab16 | slab-al64 | slab-al128 | limbo64 | reads64 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 42.7 [35.1–44.2] | 36.4 [35.4–107.9] | 36.3 [35.4–46.9] | 35.5 [34.8–36.2] | 35.8 [34.7–47.0] | 40.4 [34.8–145.0] | 35.7 [35.0–125.8] | 35.6 [34.2–51.7] | 37.3 [35.0–42.6] | 36.6 [35.7–76.1] | 38.5 [34.9–206.4] | 36.2 [34.6–43.8] |
| 2 same CCD | 119.4 [112.0–129.5] | 119.0 [107.2–211.5] | 119.6 [107.7–126.9] | 117.1 [115.1–121.7] | 80.8 [76.3–202.4] | 83.9 [79.5–173.6] | 81.4 [78.1–165.4] | 119.3 [110.5–154.4] | 118.1 [107.8–120.4] | 119.7 [116.9–191.2] | 82.2 [80.0–439.7] | 88.4 [85.9–121.4] |
| 2 cross CCD | 295.7 [289.3–314.5] | 292.5 [290.4–295.8] | 289.7 [288.4–295.8] | 290.4 [289.4–301.6] | 212.5 [211.5–288.6] | 213.1 [212.4–314.7] | 214.4 [212.4–225.5] | 264.6 [243.0–268.2] | 298.3 [296.7–303.0] | 303.9 [288.7–311.0] | 219.0 [214.0–465.3] | 212.9 [209.7–214.9] |
| 4 same CCD | 357.3 [257.8–392.4] | 362.2 [264.5–373.6] | 376.8 [276.9–382.3] | 314.0 [266.2–373.6] | 206.4 [195.1–344.2] | 223.3 [220.3–308.5] | 203.8 [175.5–274.8] | 364.1 [267.8–375.2] | 359.4 [263.7–370.6] | 364.9 [281.4–375.9] | 207.7 [199.8–761.2] | 221.5 [197.1–228.9] |
| 4 cross CCD | 619.9 [511.6–639.8] | 619.0 [232.9–636.4] | 630.7 [475.2–639.7] | 629.7 [468.0–639.2] | 408.6 [406.6–591.8] | 426.0 [424.5–505.8] | 404.1 [347.6–405.6] | 628.3 [476.1–630.3] | 632.8 [617.2–637.9] | 638.2 [220.5–649.9] | 405.5 [362.2–1171.4] | 396.2 [371.2–400.4] |
| 8 same CCD | 1017.1 [968.8–1063.9] | 1009.8 [990.1–1045.1] | 1024.2 [1002.3–1030.7] | 1005.7 [980.1–1045.0] | 587.5 [577.0–617.6] | 574.7 [560.1–636.7] | 561.6 [497.6–566.8] | 1057.3 [1041.9–1087.6] | 1003.4 [964.0–1026.7] | 1005.2 [995.1–1014.8] | 592.3 [531.6–671.4] | 567.9 [556.1–573.2] |
| 8 cross CCD | 1265.4 [1193.0–1370.2] | 1276.9 [1205.6–1291.5] | 1262.0 [1225.1–1271.1] | 1265.1 [1201.3–1275.9] | 734.6 [728.2–835.3] | 750.5 [747.5–887.3] | 741.1 [718.2–762.1] | 1230.5 [1099.5–1267.8] | 1259.2 [1185.0–1318.0] | 1268.3 [1223.1–1349.2] | 753.4 [751.4–923.5] | 700.7 [696.8–714.5] |
| 16 both CCDs | 2932.9 [2856.4–2976.0] | 2972.2 [2898.8–2999.5] | 2952.9 [2932.1–2982.6] | 2954.9 [2942.6–2985.9] | 1559.2 [1546.6–1642.2] | 1563.1 [1459.7–1605.4] | 1596.0 [1531.9–1628.2] | 2978.1 [2947.7–2993.3] | 2920.5 [2892.5–2941.8] | 2916.0 [2651.4–2966.7] | 1581.1 [1562.0–1630.9] | 1328.8 [1308.7–1338.1] |

Per op, whole process (`perf stat -e cycles:u,instructions:u,ls_any_fills_from_sys.int_cache:u,ls_any_fills_from_sys.ext_cache_local:u`; includes the prefill of 65536 keys), medians: user cycles / fills from another core's cache in the CCX / from the other CCX:

| threads | std | pad64 | al64 | al128 | hdr64 | hdr128 | al64+hdr64 | slab16 | slab-al64 | slab-al128 | limbo64 | reads64 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 2 cross CCD | 1308 / 0.58 / 4.69 | 1281 / 0.62 / 4.66 | 1272 / 0.62 / 4.63 | 1281 / 0.63 / 4.67 | 923 / 0.62 / 3.80 | 927 / 0.64 / 3.81 | 927 / 0.63 / 3.79 | 1155 / 0.63 / 4.36 | 1317 / 0.61 / 4.81 | 1340 / 0.54 / 4.83 | 937 / 0.63 / 3.84 | 924 / 0.62 / 3.71 |
| 4 same CCD | 1595 / 15.53 / 0.00 | 1598 / 16.62 / 0.00 | 1713 / 18.51 / 0.00 | 1163 / 15.05 / 0.00 | 900 / 11.40 / 0.00 | 982 / 11.88 / 0.00 | 890 / 9.70 / 0.00 | 1621 / 17.17 / 0.00 | 1562 / 14.84 / 0.00 | 1568 / 16.85 / 0.00 | 880 / 11.04 / 0.00 | 963 / 11.40 / 0.00 |
| 4 cross CCD | 2722 / 6.85 / 6.66 | 2752 / 7.61 / 6.48 | 2805 / 7.41 / 6.85 | 2806 / 7.52 / 6.95 | 1808 / 5.46 / 5.20 | 1872 / 5.47 / 5.19 | 1792 / 5.46 / 5.17 | 2798 / 7.85 / 6.80 | 2834 / 7.50 / 6.99 | 2889 / 7.79 / 7.07 | 1800 / 5.60 / 5.14 | 1724 / 5.25 / 4.75 |
| 8 same CCD | 3959 / 31.40 / 0.00 | 4372 / 30.11 / 0.00 | 4478 / 29.97 / 0.00 | 4543 / 29.53 / 0.00 | 2464 / 24.02 / 0.00 | 2550 / 23.49 / 0.00 | 2234 / 22.98 / 0.00 | 4743 / 27.39 / 0.00 | 4508 / 29.06 / 0.00 | 4535 / 29.07 / 0.00 | 2495 / 24.57 / 0.00 | 2491 / 21.52 / 0.00 |
| 8 cross CCD | 5057 / 15.49 / 8.57 | 5018 / 15.81 / 9.37 | 5568 / 16.12 / 8.28 | 5612 / 15.68 / 8.23 | 2756 / 10.92 / 7.00 | 2820 / 11.09 / 7.02 | 3179 / 10.79 / 6.29 | 4629 / 15.86 / 7.06 | 5612 / 15.91 / 8.24 | 5341 / 16.19 / 8.22 | 2768 / 10.73 / 6.46 | 2663 / 10.20 / 6.33 |
| 16 both CCDs | 12797 / 23.73 / 10.30 | 13032 / 23.78 / 10.47 | 12940 / 24.14 / 10.44 | 12917 / 23.75 / 10.34 | 6795 / 18.86 / 7.49 | 6532 / 18.74 / 7.56 | 6957 / 19.20 / 7.72 | 12603 / 23.10 / 8.68 | 12873 / 23.94 / 10.08 | 12813 / 23.93 / 10.24 | 6548 / 19.23 / 7.69 | 5560 / 15.78 / 6.85 |

Load: `uptime` 18:40:28 up 1 day,  7:56,  3 users,  load average: 10.60, 9.49, 12.65

- **One thread**: every variant runs the same (pin 1.7 ns, get 5.6–6.4, insert 35–42, churn
  36–43): the padding costs nothing measurable alone.
- **Padding or aligning std's records (modes 0–2): within spread up to 8 threads; at 16 threads
  8–10% faster for pins and gets, nothing for inserts.** MODE 0 at 16 threads: `std` 613.5
  [584.8–682.4] ns, `pad64` 580.4, `al64` 566.1 [549.0–590.6], `al128` 569.2; MODE 1: 785.0
  [720.6–833.9] against 702.5 [623.4–722.6] (`al64`), 725.8 (`al128`); MODE 2: 1157.4 against
  1183.2 and 1217.9. The probe says why there is little to gain: glibc already keeps the records
  apart. 128-byte alignment is never better than 64.
- **The pin protocol's own sharing dominates.** A pin (MODE 0) costs 1.7 ns alone and, in
  medians over the variants, 9–37 ns at two threads, 80–107 at four, 215–261 at eight and
  548–738 at sixteen: `lfm_pin`
  walks the record list from its head with a `compare_exchange` on each record until one is free,
  so every thread writes (or fails to write, which takes the line just the same) records other
  threads hold. That is true sharing, which no padding removes. Single runs at two to eight
  threads drop to 4–62 ns when the threads happen to settle on distinct records early; medians
  are the contended state.
- **Packed records (`slab16`) cost 28–35% at 16 threads, and aligning them removes it.** MODE 0
  at 16: `slab16` 738.0 [711.9–774.5] against `slab-al64` 548.4 [542.7–583.1] (+35%); MODE 1
  829.1 against 632.7 (+31%); MODE 2 1537.3 against 1201.5 (+28%); at eight threads +7–21% in
  some rows (MODE 0 across CCDs: 259.9 against 243.5; MODE 2 on one CCD: 533.0 against 441.0),
  and none in others (MODE 1, 8 on one
  CCD: 243.7 against 231.8 and `std`'s 251.4: four records to a line means fewer lines to walk).
  `slab-al128` equals `slab-al64` (548.0, 630.9; 1297.7 against 1201.5 in MODE 2 is within its
  spread of 1184–1488).
- **Splitting the header's words halves the churn (MODE 3), and it is distance, not alignment.**
  With `limbo` written on every remove and `buckets`, `mask`, `epoch` and `pins` read on every
  op, std's 40-byte header keeps all five on one line. Padding them 64 bytes apart (`hdr64`,
  whose header is only 16-aligned) takes 16 threads from 2932.9 [2856.4–2976.0] to 1559.2
  [1546.6–1642.2] ns (−47%), eight on one CCD from 1017.1 to 587.5 (−42%), two on one CCD from
  119.4 to 80.8 (−32%), two across CCDs from 295.7 to 212.5 (−28%). Moving only `buckets` and
  `mask` off (`reads64`) does as well or better (1328.8 at 16, −55%); moving only `limbo` off
  (`limbo64`) as well (1581.1). Fills from other cores per op fall with it (16 threads: 23.7 →
  18.9 in the CCX, 10.3 → 7.5 across). 128 bytes of distance (`hdr128`, 1563.1) equal 64. In
  modes 0–2 nothing writes the header, and the split shows nothing.
- **Placement matters more than padding.** Inserts across CCDs cost 1.5–2.1× the same count on
  one CCD (MODE 2: 186 against 87 ns at two threads, 643 against 430 at eight), and no variant
  changes that ratio.

## (b) SIMD data alignment

### Load-bound kernels

Load: `uptime` 18:40:28 up 1 day,  7:56,  3 users,  load average: 10.60, 9.49, 12.65

#### Kernel 0: sum (`+%`, `paddb`); bytes per cycle (cycles from `perf stat`'s cycles over its task-clock), 5 runs, CPU 2

Weir `Simd<u8, 16>`:

| size | offset 0 | offset 8 | offset 16 | offset 32 | offset 48 |
|---|---|---|---|---|---|
| 16 KiB (L1) | 30.18 [15.56–30.21] | 24.19 [24.16–24.24] | 30.11 [24.36–30.15] | 30.18 [26.22–30.20] | 30.15 [27.74–30.18] |
| 256 KiB (L2) | 24.71 [23.93–25.10] | 22.62 [15.09–22.63] | 26.43 [20.79–26.95] | 25.33 [24.32–25.59] | 26.76 [24.96–26.92] |
| 8 MiB (L3) | 22.43 [21.89–22.82] | 21.55 [21.51–21.78] | 24.29 [23.41–24.45] | 23.38 [19.34–23.59] | 24.40 [23.99–24.55] |
| 256 MiB (DRAM) | 7.35 [6.15–7.39] | 7.18 [3.45–7.33] | 7.29 [3.13–7.35] | 7.24 [3.22–7.25] | 7.19 [6.22–7.43] |

C `_mm_loadu_si128`:

| size | offset 0 | offset 8 | offset 16 | offset 32 | offset 48 |
|---|---|---|---|---|---|
| 16 KiB (L1) | 29.99 [25.75–30.01] | 24.08 [24.02–24.10] | 30.00 [23.70–30.05] | 30.00 [25.84–30.05] | 29.99 [29.95–30.06] |
| 256 KiB (L2) | 23.83 [22.66–24.07] | 21.32 [15.17–21.37] | 24.02 [23.82–24.15] | 23.92 [23.05–24.29] | 27.09 [24.50–27.11] |
| 8 MiB (L3) | 22.89 [22.76–22.98] | 20.79 [20.71–20.88] | 22.93 [21.64–23.15] | 22.96 [22.86–23.35] | 24.49 [23.75–24.68] |
| 256 MiB (DRAM) | 7.12 [5.14–7.21] | 7.18 [4.49–7.27] | 7.09 [2.22–7.34] | 7.30 [5.32–7.39] | 7.35 [6.09–7.37] |

Weir `Simd<u8, 32>` (AVX2):

| size | offset 0 | offset 8 | offset 16 | offset 32 | offset 48 |
|---|---|---|---|---|---|
| 16 KiB (L1) | 54.36 [35.66–54.69] | 31.96 [31.87–31.99] | 31.86 [30.15–31.88] | 54.42 [46.41–54.52] | 31.24 [31.03–31.28] |
| 256 KiB (L2) | 31.63 [31.35–31.84] | 31.59 [23.38–31.75] | 31.60 [29.70–31.72] | 31.55 [29.06–31.75] | 30.29 [28.60–31.64] |
| 8 MiB (L3) | 25.28 [25.00–25.59] | 25.29 [24.19–25.36] | 25.42 [24.58–25.62] | 25.53 [24.74–25.60] | 25.25 [24.55–25.48] |
| 256 MiB (DRAM) | 7.96 [5.75–8.26] | 7.67 [5.42–8.14] | 8.10 [3.14–8.17] | 8.16 [3.46–8.24] | 8.12 [7.76–8.15] |

C `_mm256_loadu_si256` (AVX2):

| size | offset 0 | offset 8 | offset 16 | offset 32 | offset 48 |
|---|---|---|---|---|---|
| 16 KiB (L1) | 58.80 [58.75–58.92] | 33.10 [32.74–33.10] | 33.10 [32.15–33.12] | 58.60 [45.85–58.81] | 32.89 [32.88–32.91] |
| 256 KiB (L2) | 31.68 [30.27–31.83] | 31.65 [22.93–31.73] | 31.53 [30.29–31.78] | 31.63 [30.86–31.77] | 31.72 [31.60–31.77] |
| 8 MiB (L3) | 25.94 [25.54–26.02] | 25.79 [25.62–25.87] | 25.87 [23.52–26.04] | 25.92 [25.08–26.03] | 25.87 [25.48–25.90] |
| 256 MiB (DRAM) | 8.04 [2.02–8.19] | 7.98 [1.94–8.14] | 8.10 [3.02–8.21] | 8.17 [5.86–8.25] | 8.17 [7.09–8.25] |

#### Kernel 1: compare (`simd_eq`, `to_bits`); bytes per cycle (cycles from `perf stat`'s cycles over its task-clock), 5 runs, CPU 2

Weir `Simd<u8, 16>`:

| size | offset 0 | offset 8 | offset 16 | offset 32 | offset 48 |
|---|---|---|---|---|---|
| 16 KiB (L1) | 20.69 [20.27–20.69] | 20.62 [17.08–20.67] | 20.69 [18.04–20.69] | 20.66 [18.77–20.70] | 20.70 [11.90–20.71] |
| 256 KiB (L2) | 20.50 [11.09–20.80] | 19.01 [17.73–19.27] | 20.16 [12.99–21.04] | 20.05 [11.20–21.07] | 20.11 [11.19–20.23] |
| 8 MiB (L3) | 19.56 [9.77–19.86] | 17.99 [16.72–18.36] | 20.22 [6.80–20.50] | 20.22 [19.42–20.53] | 20.05 [19.69–20.51] |
| 256 MiB (DRAM) | 7.08 [5.46–7.12] | 6.82 [6.01–7.04] | 6.99 [3.77–7.09] | 6.95 [6.28–7.06] | 7.04 [4.70–7.10] |

C `_mm_loadu_si128`:

| size | offset 0 | offset 8 | offset 16 | offset 32 | offset 48 |
|---|---|---|---|---|---|
| 16 KiB (L1) | 20.60 [20.55–20.63] | 20.51 [16.92–20.54] | 20.60 [18.08–20.61] | 20.61 [17.44–20.61] | 20.60 [12.07–20.62] |
| 256 KiB (L2) | 20.51 [11.77–20.95] | 18.40 [11.53–18.92] | 20.97 [20.12–21.02] | 20.78 [11.82–21.08] | 20.86 [11.74–21.03] |
| 8 MiB (L3) | 20.38 [20.20–20.53] | 18.41 [18.07–18.53] | 20.33 [19.83–20.40] | 20.22 [19.40–20.51] | 20.39 [19.49–20.53] |
| 256 MiB (DRAM) | 7.12 [4.71–7.15] | 6.91 [3.67–7.05] | 7.03 [2.10–7.14] | 6.98 [6.66–7.13] | 6.93 [5.34–7.05] |

Weir `Simd<u8, 32>` (AVX2):

| size | offset 0 | offset 8 | offset 16 | offset 32 | offset 48 |
|---|---|---|---|---|---|
| 16 KiB (L1) | 59.44 [59.02–61.49] | 39.13 [35.11–39.25] | 39.05 [37.39–39.14] | 61.59 [55.92–61.79] | 39.09 [33.29–39.28] |
| 256 KiB (L2) | 31.71 [25.91–31.82] | 30.27 [23.36–31.61] | 31.65 [28.67–31.72] | 30.15 [24.59–31.07] | 31.12 [23.13–31.65] |
| 8 MiB (L3) | 25.49 [25.17–25.81] | 24.73 [24.31–25.41] | 24.75 [23.13–25.33] | 25.03 [24.83–25.57] | 25.14 [24.04–25.32] |
| 256 MiB (DRAM) | 8.10 [6.49–8.19] | 8.00 [5.08–8.11] | 7.97 [4.98–8.08] | 8.06 [7.95–8.22] | 7.99 [6.05–8.12] |

C `_mm256_loadu_si256` (AVX2):

| size | offset 0 | offset 8 | offset 16 | offset 32 | offset 48 |
|---|---|---|---|---|---|
| 16 KiB (L1) | 40.12 [40.10–40.18] | 38.44 [35.27–38.49] | 38.25 [36.46–38.47] | 40.11 [25.51–40.17] | 38.19 [21.20–38.25] |
| 256 KiB (L2) | 31.44 [30.74–31.50] | 31.62 [21.95–31.63] | 31.52 [21.18–31.60] | 31.49 [25.32–31.78] | 30.32 [19.67–31.43] |
| 8 MiB (L3) | 25.60 [23.94–25.83] | 25.59 [24.43–25.69] | 25.54 [24.77–25.84] | 25.80 [25.22–25.84] | 25.55 [24.91–25.69] |
| 256 MiB (DRAM) | 7.90 [6.05–8.14] | 7.68 [2.51–8.11] | 7.98 [6.66–8.12] | 7.97 [7.89–8.19] | 7.92 [4.87–8.16] |

Load: `uptime` 18:59:22 up 1 day,  8:15,  3 users,  load average: 3.44, 11.63, 14.65

- **16-byte loads lose only when one crosses a line, and only from L1.** At offset 8 one load in
  four crosses a 64-byte line: Weir's sum runs 24.19 bytes per cycle in L1 against 30.11–30.18
  at offsets 0, 16, 32 and 48 (−20%; C 24.08 against 29.99–30.00). The AMD guide gives the
  mechanism: a load that spans a 64-byte boundary takes two cycles in the load-store pipeline
  instead of one ([AMD 56665 §2.6.2][amd]). From L2 offset 8 is the lowest column (22.62 against
  24.71–26.76; L3 21.55 against 22.43–24.40), but the line-aligned offsets also spread by 8%
  among themselves there, and from DRAM all offsets are equal (7.18–7.35). A 16-aligned base
  (offsets 16, 32, 48) never runs slower than a 64-aligned one.
- **32-byte AVX2 loads want 32-byte alignment, again only in L1.** At offsets 8, 16 and 48 every
  other load crosses a line: Weir's sum runs 31.24–31.96 bytes per cycle against 54.36 and 54.42
  at offsets 0 and 32 (0.57–0.59×), C 32.89–33.10 against 58.60–58.80 (0.56×); the compare runs
  39.05–39.13 against 59.44–61.59 (0.63–0.66×). The guide again: "aligning them to a 32-byte boundary
  provides a performance advantage" ([AMD 56665 §2.6.2][amd]). From L2 on every offset is within
  5% (31.6, 25.3, 8.0 bytes per cycle).
- **Weir's codegen shows the same sensitivity as C's.** Its 32-lane sum reaches 0.92× C's
  bytes per cycle at offset 0 (54.36 against 58.80) and loses the same share at a split; its
  32-lane compare is faster than the C twin (59.44 against 40.12, which is bound elsewhere and
  so shows no split penalty). The 16-lane compare is bound at about 20.7 bytes per cycle in L1
  by the mask work, whatever the offset; from L2 offset 8 costs it 5–11%.

### std::map's tag groups

Load: `uptime` 18:59:22 up 1 day,  8:15,  3 users,  load average: 3.44, 11.63, 14.65

6 rounds of 700000 inserts into a map growing from empty, each followed by 700000 hits and 700000 misses; 5 runs, CPU 2; counters for the whole process, in millions:

| tag buffer offset mod 64 | insert ms | lookup ms | Mcycles | Minstr | L1d load misses |
|---|---|---|---|---|---|
| 64 (`malloc`'s placement, std today) | 78.9 [78.5–79.2] | 65.3 [65.0–65.8] | 604.5 [601.5–606.7] | 1025.3 | 42.21 |
| 0 | 77.9 [77.5–78.2] | 65.3 [64.9–66.2] | 599.4 [596.3–602.7] | 1025.3 | 42.19 |
| 16 | 77.8 [74.3–79.1] | 65.9 [64.1–66.6] | 601.9 [588.8–610.8] | 1025.3 | 42.19 |
| 32 | 79.2 [78.2–81.0] | 66.1 [64.6–66.7] | 608.1 [597.4–617.3] | 1025.3 | 42.20 |
| 48 | 78.0 [74.0–78.5] | 65.0 [64.5–66.0] | 597.4 [589.7–605.9] | 1025.3 | 42.18 |
| 8 | 79.5 [79.1–79.7] | 66.1 [65.9–67.2] | 612.3 [609.4–616.1] | 1025.3 | 46.37 |
| 56 | 79.6 [79.2–80.3] | 66.9 [66.4–67.3] | 615.2 [611.7–621.7] | 1025.3 | 46.47 |

Load: `uptime` 18:59:27 up 1 day,  8:15,  3 users,  load average: 3.38, 11.34, 14.52

- **Today's tags (16-aligned) run as 64-aligned ones.** `malloc`'s placement takes 604.5
  [601.5–606.7] million cycles against 599.4 [596.3–602.7] with the tags 64-aligned and
  597.4–608.1 at 16, 32 and 48: within the spread, the same instructions (1025.3 M) and L1d
  misses (42.2 M). Lookups take 65.0–66.1 ms at every 16-aligned offset.
- **Tags at 8 mod 16 (one group load in four crossing a line, as an 8-aligned arena could place
  them) cost 1–3%**: 612.3 and 615.2 million cycles at 8 and 56 (+1.3–1.8% on today's, +2.2–2.6%
  on 64-aligned), 10% more L1d misses (46.4 M), lookups 66.1–66.9 ms.
- hashbrown aligns its control bytes to the group width (`ctrl_align` is the larger of the
  bucket type's alignment and `Group::WIDTH`) but probes with unaligned group loads from any slot
  (`Group::load` is `_mm_loadu_si128` at `h1(hash) & bucket_mask`), so its probe loads do cross
  lines ([hashbrown][hb], `src/raw.rs` `TableLayout`, `probe_seq`; `src/control/group/sse2.rs`;
  at f7bae3d1). Std's map, probing aligned groups (decision 3866), never does while its buffer
  is 16-aligned.

## Verdicts

- **(a) False sharing.** Over-aligning std::lockfree's pin records buys nothing measurable up
  to eight threads and 8–10% for pins and gets at sixteen, because glibc's per-thread arenas
  already keep them on separate lines; where an allocator packs them four to a line (a bump
  allocator), aligning them to 64 bytes recovers 28–35% at sixteen threads. Separating the map
  header's hot words by 64 bytes of padding, without aligning anything, halves the time of a
  workload that removes (28–55% at two to sixteen threads) and changes nothing for pins, gets
  and inserts. 128 bytes never beat 64: not for counters in L1, not for pin records or header
  words; for lines that miss across CCDs, 128-byte pairing recovered a quarter of the cost and
  only page-sized separation all of it.
- **(b) SIMD.** Alignment to the vector's width matters only for data in L1: a 16-byte vector
  load that crosses a line costs 20% of an L1-bound loop at one load in four; a 32-byte one 41–44%
  at one in two. From L2 outward no offset moves the numbers beyond the offsets' own spread.
  Aligning past the vector's width (64 for a 16- or 32-byte vector) buys nothing. Std::map's
  tag groups are already 16-aligned through `malloc`, and 64-aligning them changes nothing;
  8-aligned tags cost 1–3%.

Not measured: Linux `O_DIRECT` buffers, whose alignment (`statx`'s `STATX_DIOALIGN`,
`stx_dio_mem_align` ([statx(2)][statx])) is a requirement, not a speed; the interpreter, whose
placement is not a machine's; any CPU but this one (Intel's 128-byte spatial prefetcher, Arm's
128-byte lines on some cores).

## (c) std::lockfree before and after its layout (decisions 3876–3878)

`QUIET=4 STD_WEIRS=base=../weir-AlignBase/target/release/weir,align=../weir-AlignFinish/target/release/weir bash bench/align/run.sh stdlockfree`
on 2026-11-05, on the same machine, toolchain and settings as the rest of this file (clang 23.1.4),
after every build and gate of the branch had finished and with no other build running (one-minute
load 2.8 at the start, 5.0 at the end; each round waited for it to fall below 4). `base` is
`weir` at af4763bf (std's map before: a 40-byte header, 16-byte pin records); `align` is `weir` at
74d5eab0 (branch `align-finish`: `buckets`/`mask` alone in the header's first 128 bytes, `epoch`,
`pins` and `limbo` in one `CachePadded`, `LfmPin: align(128)`; header 256 bytes, pin records 128).
Each is a fresh `cargo build --release` of its tree without `RUSTC_WRAPPER`, and each embeds its
own std, so `bench/align/stdlockfree.weir` (the same program, std's public API only) measures one
std against the other. A second run (`RUNS=9 LF_MODES=123 SL_THREADS=1,8,16`, same command
otherwise) repeated the cells where `align` looked slower.

### First run (5 runs per cell, every mode)

Load: `uptime` 20:31:08 up 1 day,  9:47,  3 users,  load average: 2.76, 8.77, 13.58

#### MODE 0: pin and unpin, 2000000 ops per thread

Wall nanoseconds per op per thread (the `par` alone, `CLOCK_MONOTONIC`), 5 runs:

| threads | base | align |
|---|---|---|
| 1 | 1.7 [1.6–1.7] | 1.7 [1.7–1.7] |
| 2 same CCD | 28.2 [27.8–28.4] | 28.6 [28.5–28.7] |
| 2 cross CCD | 20.3 [19.7–22.8] | 20.0 [18.8–20.9] |
| 8 same CCD | 220.4 [216.8–274.3] | 221.2 [153.8–229.0] |
| 8 cross CCD | 282.3 [238.0–302.4] | 232.9 [232.7–246.9] |
| 16 both CCDs | 579.4 [558.2–678.7] | 574.0 [557.1–615.1] |

Per op, whole process (`perf stat -e cycles:u,instructions:u,ls_any_fills_from_sys.int_cache:u,ls_any_fills_from_sys.ext_cache_local:u`; includes the prefill of 65536 keys and the map's drop, which frees every node left), medians: user cycles / fills from another core's cache in the CCX / from the other CCX:

| threads | base | align |
|---|---|---|
| 1 | 13 / 0.05 / 0.00 | 18 / 0.02 / 0.00 |
| 2 same CCD | 137 / 1.05 / 0.00 | 139 / 1.05 / 0.00 |
| 2 cross CCD | 97 / 0.02 / 0.13 | 95 / 0.02 / 0.13 |
| 8 same CCD | 1024 / 4.50 / 0.00 | 1023 / 4.65 / 0.00 |
| 8 cross CCD | 1261 / 2.44 / 0.68 | 1048 / 2.34 / 0.66 |
| 16 both CCDs | 2577 / 3.60 / 0.71 | 2557 / 3.63 / 0.78 |

#### MODE 1: pin, get, 2000000 ops per thread

Wall nanoseconds per op per thread (the `par` alone, `CLOCK_MONOTONIC`), 5 runs:

| threads | base | align |
|---|---|---|
| 1 | 5.6 [5.1–6.2] | 6.1 [5.9–6.5] |
| 2 same CCD | 31.9 [30.5–32.2] | 31.8 [14.8–32.0] |
| 2 cross CCD | 30.1 [30.0–30.3] | 30.4 [30.1–30.4] |
| 8 same CCD | 251.3 [246.9–287.0] | 241.7 [238.7–252.9] |
| 8 cross CCD | 332.7 [294.4–343.6] | 312.7 [301.4–316.0] |
| 16 both CCDs | 707.2 [692.1–710.3] | 699.9 [680.4–733.7] |

Per op, whole process (`perf stat -e cycles:u,instructions:u,ls_any_fills_from_sys.int_cache:u,ls_any_fills_from_sys.ext_cache_local:u`; includes the prefill of 65536 keys and the map's drop, which frees every node left), medians: user cycles / fills from another core's cache in the CCX / from the other CCX:

| threads | base | align |
|---|---|---|
| 1 | 37 / 2.12 / 0.00 | 36 / 2.11 / 0.00 |
| 2 same CCD | 153 / 3.19 / 0.00 | 153 / 3.17 / 0.00 |
| 2 cross CCD | 144 / 2.10 / 0.23 | 147 / 2.08 / 0.23 |
| 8 same CCD | 1147 / 7.22 / 0.00 | 1090 / 7.16 / 0.00 |
| 8 cross CCD | 1507 / 5.06 / 0.91 | 1415 / 5.17 / 0.85 |
| 16 both CCDs | 3140 / 6.43 / 1.01 | 3090 / 6.57 / 0.94 |

#### MODE 2: pin, insert, 500000 ops per thread

Wall nanoseconds per op per thread (the `par` alone, `CLOCK_MONOTONIC`), 5 runs:

| threads | base | align |
|---|---|---|
| 1 | 24.6 [23.6–26.1] | 22.0 [21.7–22.2] |
| 2 same CCD | 55.0 [51.1–58.5] | 50.7 [50.2–58.8] |
| 2 cross CCD | 176.4 [174.0–178.2] | 174.3 [174.1–178.8] |
| 8 same CCD | 230.1 [228.6–232.4] | 238.8 [236.9–254.2] |
| 8 cross CCD | 455.0 [438.3–461.0] | 460.3 [441.5–473.9] |
| 16 both CCDs | 713.2 [704.9–717.4] | 726.5 [721.6–737.6] |

Per op, whole process (`perf stat -e cycles:u,instructions:u,ls_any_fills_from_sys.int_cache:u,ls_any_fills_from_sys.ext_cache_local:u`; includes the prefill of 65536 keys and the map's drop, which frees every node left), medians: user cycles / fills from another core's cache in the CCX / from the other CCX:

| threads | base | align |
|---|---|---|
| 1 | 231 / 1.35 / 0.00 | 211 / 1.58 / 0.00 |
| 2 same CCD | 367 / 3.64 / 0.00 | 336 / 3.34 / 0.00 |
| 2 cross CCD | 917 / 0.95 / 2.22 | 942 / 0.86 / 2.37 |
| 8 same CCD | 1220 / 13.23 / 0.00 | 1256 / 14.34 / 0.00 |
| 8 cross CCD | 2185 / 9.92 / 3.03 | 2227 / 10.27 / 3.20 |
| 16 both CCDs | 3272 / 13.44 / 2.99 | 3326 / 13.97 / 3.07 |

#### MODE 3: pin, insert, remove; collect every 64, 500000 ops per thread

Wall nanoseconds per op per thread (the `par` alone, `CLOCK_MONOTONIC`), 5 runs:

| threads | base | align |
|---|---|---|
| 1 | 29.4 [29.0–31.4] | 32.2 [30.8–36.5] |
| 2 same CCD | 180.9 [175.1–182.2] | 173.1 [168.5–187.9] |
| 2 cross CCD | 354.1 [335.1–358.1] | 323.9 [196.1–332.4] |
| 8 same CCD | 1036.4 [1034.3–1039.3] | 674.4 [663.8–675.7] |
| 8 cross CCD | 1374.9 [1368.4–1387.2] | 998.9 [968.0–1012.9] |
| 16 both CCDs | 2913.6 [2006.6–2929.3] | 1133.1 [1106.6–1608.4] |

Per op, whole process (`perf stat -e cycles:u,instructions:u,ls_any_fills_from_sys.int_cache:u,ls_any_fills_from_sys.ext_cache_local:u`; includes the prefill of 65536 keys and the map's drop, which frees every node left), medians: user cycles / fills from another core's cache in the CCX / from the other CCX:

| threads | base | align |
|---|---|---|
| 1 | 163 / 1.19 / 0.00 | 195 / 1.03 / 0.00 |
| 2 same CCD | 516 / 5.74 / 0.00 | 478 / 5.44 / 0.00 |
| 2 cross CCD | 1081 / 0.41 / 3.74 | 964 / 0.37 / 3.32 |
| 8 same CCD | 4674 / 35.33 / 0.00 | 2900 / 30.06 / 0.00 |
| 8 cross CCD | 5210 / 18.14 / 12.13 | 2993 / 11.48 / 8.56 |
| 16 both CCDs | 12452 / 25.71 / 12.64 | 2185 / 27.96 / 0.09 |


Load: `uptime` 20:34:10 up 1 day,  9:50,  3 users,  load average: 4.95, 7.04, 12.03

### Second run (9 runs per cell, modes 1–3 at 1, 8 and 16 threads)

Load: `uptime` 20:34:24 up 1 day,  9:50,  3 users,  load average: 3.85, 6.69, 11.84

#### MODE 1: pin, get, 2000000 ops per thread

Wall nanoseconds per op per thread (the `par` alone, `CLOCK_MONOTONIC`), 9 runs:

| threads | base | align |
|---|---|---|
| 1 | 5.1 [5.1–5.3] | 6.0 [5.6–6.4] |
| 8 same CCD | 251.4 [237.8–263.9] | 241.3 [233.6–242.5] |
| 8 cross CCD | 307.9 [296.8–342.6] | 305.3 [293.4–331.9] |
| 16 both CCDs | 707.7 [691.4–783.7] | 686.4 [673.3–731.5] |

Per op, whole process (`perf stat -e cycles:u,instructions:u,ls_any_fills_from_sys.int_cache:u,ls_any_fills_from_sys.ext_cache_local:u`; includes the prefill of 65536 keys and the map's drop, which frees every node left), medians: user cycles / fills from another core's cache in the CCX / from the other CCX:

| threads | base | align |
|---|---|---|
| 1 | 30 / 2.14 / 0.00 | 36 / 2.11 / 0.00 |
| 8 same CCD | 1149 / 7.11 / 0.00 | 1086 / 7.15 / 0.00 |
| 8 cross CCD | 1369 / 5.19 / 0.85 | 1373 / 5.16 / 0.83 |
| 16 both CCDs | 3140 / 6.45 / 1.02 | 3034 / 6.46 / 0.88 |

#### MODE 2: pin, insert, 500000 ops per thread

Wall nanoseconds per op per thread (the `par` alone, `CLOCK_MONOTONIC`), 9 runs:

| threads | base | align |
|---|---|---|
| 1 | 23.8 [22.8–26.4] | 21.8 [21.6–23.5] |
| 8 same CCD | 233.3 [230.1–253.0] | 242.4 [238.4–251.2] |
| 8 cross CCD | 451.0 [443.2–485.0] | 456.1 [448.2–484.7] |
| 16 both CCDs | 706.3 [693.4–722.1] | 722.1 [705.7–743.8] |

Per op, whole process (`perf stat -e cycles:u,instructions:u,ls_any_fills_from_sys.int_cache:u,ls_any_fills_from_sys.ext_cache_local:u`; includes the prefill of 65536 keys and the map's drop, which frees every node left), medians: user cycles / fills from another core's cache in the CCX / from the other CCX:

| threads | base | align |
|---|---|---|
| 1 | 225 / 1.38 / 0.00 | 213 / 1.58 / 0.00 |
| 8 same CCD | 1226 / 13.34 / 0.00 | 1254 / 14.19 / 0.00 |
| 8 cross CCD | 2155 / 9.74 / 3.10 | 2174 / 10.48 / 3.26 |
| 16 both CCDs | 3238 / 13.37 / 2.88 | 3296 / 14.14 / 3.02 |

#### MODE 3: pin, insert, remove; collect every 64, 500000 ops per thread

Wall nanoseconds per op per thread (the `par` alone, `CLOCK_MONOTONIC`), 9 runs:

| threads | base | align |
|---|---|---|
| 1 | 29.6 [28.9–31.8] | 31.0 [29.5–33.6] |
| 8 same CCD | 1039.9 [1038.3–1055.0] | 676.1 [669.3–678.3] |
| 8 cross CCD | 1367.8 [620.0–1385.3] | 994.4 [943.9–1007.0] |
| 16 both CCDs | 2015.2 [1997.4–2932.2] | 1123.6 [1116.6–1525.2] |

Per op, whole process (`perf stat -e cycles:u,instructions:u,ls_any_fills_from_sys.int_cache:u,ls_any_fills_from_sys.ext_cache_local:u`; includes the prefill of 65536 keys and the map's drop, which frees every node left), medians: user cycles / fills from another core's cache in the CCX / from the other CCX:

| threads | base | align |
|---|---|---|
| 1 | 162 / 1.18 / 0.00 | 184 / 1.12 / 0.00 |
| 8 same CCD | 4659 / 35.28 / 0.00 | 2873 / 29.92 / 0.00 |
| 8 cross CCD | 5162 / 18.44 / 11.87 | 2937 / 11.57 / 8.38 |
| 16 both CCDs | 4510 / 41.75 / 0.20 | 2172 / 27.75 / 0.08 |


Load: `uptime` 20:38:43 up 1 day,  9:54,  3 users,  load average: 4.89, 5.51, 10.10

### Verdict

- **Removes (MODE 3) are much faster from two threads on**: 35% less time per op at 8 threads on
  one CCD (1036.4 → 674.4 and 1039.9 → 676.1 ns, disjoint ranges in both runs), 27% across CCDs
  (1374.9 → 998.9, 1367.8 → 994.4), and 44–61% at 16 (2015.2–2913.6 → 1123.6–1133.1; the base
  is bimodal there), with fills from other cores' caches down to match (8 cross CCD: 18.1 →
  11.5 in the CCX, 12.1 → 8.6 from the other). At two threads it is 4–9% (within spread on one
  CCD). That is decision 3875's `reads64` prediction carried over to the real std.
- **Gets (MODE 1)** are 1–6% faster at 8 and 16 threads, within or at the edge of the spread.
- **Padding makes three things slower.** A single thread's pin-and-get takes 0.5–0.9 ns more per
  op (5.6 → 6.1 and 5.1 → 6.0 ns, +9% and +18%; whole-process user cycles per op 30 → 36 in the
  second run, 37 → 36 in the first), disjoint ranges in the second run. A single thread's remove workload is 5–10% slower (29.4 → 32.2, 29.6 → 31.0 ns;
  ranges overlap in both runs; user cycles per op 163 → 195 and 162 → 184). Inserts (MODE 2) are 2–4% slower at 8 threads on one CCD and at
  16 (230.1 → 238.8 and 233.3 → 242.4 ns; 713.2 → 726.5 and 706.3 → 722.1 ns), with slightly more
  cross-core fills; a single thread's inserts are 8–11% faster. Pins alone (MODE 0) are unchanged
  but for 8 threads across CCDs (282.3 → 232.9, base spread 238–302).
- **Memory**: the map's header grows from 40 to 256 bytes (alignment 8 → 128) and each pin record
  from 16 to 128 bytes, a fixed cost per map and per pinned thread; nodes and buckets are
  unchanged.
- **Net**: the layout buys what it was for, the contended remove path, by a third to a half, at a
  cost of under a nanosecond per uncontended get and a few percent on contended inserts.

AMD 56665 is the *Software Optimization Guide for AMD Family 19h Processors*, rev. 3.00,
November 2020 (Zen 3).

[layout]: https://doc.rust-lang.org/std/alloc/struct.Layout.html
[c2c]: https://man7.org/linux/man-pages/man1/perf-c2c.1.html
[bumpalo]: https://docs.rs/bumpalo/latest/bumpalo/
[cp]: https://github.com/crossbeam-rs/crossbeam/blob/master/crossbeam-utils/src/cache_padded.rs
[zigcl]: https://github.com/ziglang/zig/blob/master/lib/std/atomic.zig
[intel]: https://www.intel.com/content/dam/doc/manual/64-ia-32-architectures-optimization-manual.pdf
[amd]: https://docs.amd.com/api/khub/documents/evLVi6~ZqtLjeStmBSVThA/content
[glibc]: https://sourceware.org/glibc/manual/latest/html_node/Memory-Allocation-Tunables.html
[hb]: https://github.com/rust-lang/hashbrown
[statx]: https://man7.org/linux/man-pages/man2/statx.2.html
