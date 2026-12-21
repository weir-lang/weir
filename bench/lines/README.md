# bench/lines

How fast `std::bytes::lines` splits line-oriented input, and `std::scan::find` finds a byte a
given distance away, on short and long lines (decisions 12480–12489). `lines.weir` builds about
4 MiB of lines of one length, ending in `\n` or `\r\n`, and walks them: through
`std::bytes::lines` (`lines`), through a plain byte loop (`plain`), through base 0f03e5e63's
`lines` copied into the program (`before`: one `split_once`, so one `std::scan::find`, per line),
and by one `std::scan::find` per line (`find`, whose needle is then the line's length away from
where each call starts). `run.sh` builds it with each `weir` it is given, at the x86-64 baseline
(`weir build -O`) and for the host (`--target-cpu native`), checks that every walk folds the same
hash, and prints the tables below; its header says what each figure is.

```
WEIRS=base=/path/to/base/weir,tip=target/release/weir bash bench/lines/run.sh
```

A `weir` embeds its std, so `base` is a `weir` built from the base tree. `plain` reads no std,
and `before` reads only `split_once` and `find`: their rows move with what else the binary holds
(LLVM inlines the walks into `main` differently), which is the noise of a row whose code did not
change. `before`'s tip column shows it: its source and the `split_once` and `find` it calls are
the same at both commits, and its 1-byte row reads 32.5 instructions a byte in the base's binary
and 22.5 in the branch's; `find`'s rows move by one instruction the same way.

## Results, base 0f03e5e63 against the branch

Host AMD Ryzen 9 5950X (Zen 3), Linux 7.3.6, clang 23.1.5; both `weir` built with
`cargo build --profile measure`, `base` at 0f03e5e63 and `tip` at eb3a89ba3 (run again at
c85c178ff, after decision 12481's changes to `FindAll::next`: every cell the same);
`perf stat -e instructions:u`, (I(17 rounds) − I(1)) / 16 per input byte, per call for `find`,
median of 3, pinned to one cpu. Cycles were not measured in that session (the one-minute load
stayed between 20 and 38, above `LOAD_MAX`); "Cycles" below has them from a later run.

Instructions per byte, baseline (`weir build -O`):

| walk | ending | 1 base | 1 tip | 5 base | 5 tip | 40 base | 40 tip | 80 base | 80 tip | 1024 base | 1024 tip | 65536 base | 65536 tip |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| lines | `\n` | 32.5 | 12.906 | 10.833 | 4.573 | 1.585 | 1.016 | 1.074 | 0.702 | 0.407 | 0.372 | 0.345 | 0.344 |
| lines | `\r\n` | 21.667 | 8.74 | 9.286 | 3.978 | 1.548 | 1.002 | 1.061 | 0.697 | 0.406 | 0.372 | 0.345 | 0.344 |
| plain | `\n` | 12.0 | 12.0 | 8.0 | 8.0 | 6.293 | 6.293 | 6.148 | 6.148 | 6.012 | 6.012 | 6.0 | 6.0 |
| plain | `\r\n` | 10.0 | 10.0 | 7.714 | 7.714 | 6.286 | 6.286 | 6.146 | 6.146 | 6.012 | 6.012 | 6.0 | 6.0 |
| before | `\n` | 32.5 | 22.5 | 10.833 | 7.5 | 1.585 | 1.098 | 1.074 | 0.827 | 0.407 | 0.387 | 0.345 | 0.344 |
| before | `\r\n` | 21.667 | 15.0 | 9.286 | 6.429 | 1.548 | 1.071 | 1.061 | 0.817 | 0.406 | 0.387 | 0.345 | 0.344 |

`find`, instructions per call by distance to the needle, baseline (its source is the base's):

| walk | 0 base | 0 tip | 1 base | 1 tip | 4 base | 4 tip | 8 base | 8 tip | 16 base | 16 tip | 64 base | 64 tip | 4096 base | 4096 tip |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| find | 41.0 | 40.0 | 41.0 | 40.0 | 41.0 | 40.0 | 41.0 | 40.0 | 41.0 | 40.0 | 64.001 | 63.001 | 1513.043 | 1512.042 |

Instructions per byte, native (`--target-cpu native`, AVX2):

| walk | ending | 1 base | 1 tip | 5 base | 5 tip | 40 base | 40 tip | 80 base | 80 tip | 1024 base | 1024 tip | 65536 base | 65536 tip |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| lines | `\n` | 26.5 | 11.219 | 8.833 | 3.885 | 1.293 | 0.755 | 0.778 | 0.477 | 0.208 | 0.182 | 0.157 | 0.157 |
| lines | `\r\n` | 17.667 | 7.552 | 7.571 | 3.362 | 1.262 | 0.743 | 0.768 | 0.473 | 0.208 | 0.182 | 0.157 | 0.157 |
| plain | `\n` | 11.0 | 11.0 | 6.833 | 6.833 | 5.061 | 5.061 | 4.907 | 4.907 | 4.762 | 4.762 | 4.75 | 4.75 |
| plain | `\r\n` | 9.0 | 9.0 | 6.571 | 6.571 | 5.048 | 5.048 | 4.902 | 4.902 | 4.762 | 4.762 | 4.75 | 4.75 |
| before | `\n` | 26.5 | 16.5 | 8.833 | 5.5 | 1.293 | 0.805 | 0.778 | 0.531 | 0.208 | 0.188 | 0.157 | 0.157 |
| before | `\r\n` | 17.667 | 11.0 | 7.571 | 4.714 | 1.262 | 0.786 | 0.768 | 0.524 | 0.208 | 0.188 | 0.157 | 0.157 |

`find`, instructions per call by distance to the needle, native:

| walk | 0 base | 0 tip | 1 base | 1 tip | 4 base | 4 tip | 8 base | 8 tip | 16 base | 16 tip | 64 base | 64 tip | 4096 base | 4096 tip |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| find | 27.0 | 28.0 | 27.0 | 28.0 | 27.0 | 28.0 | 27.0 | 28.0 | 27.0 | 28.0 | 37.001 | 38.001 | 667.042 | 668.04 |

- `lines` takes 2.3 to 2.5 times fewer instructions a byte on 1- and 5-byte lines, 1.5
  (baseline) and 1.6 (native) times fewer on 80-byte lines, 9% and 13% fewer on 1024-byte
  lines, and the same on 65536-byte ones: each 64-byte block is loaded and compared once
  (`std::scan::find_all` keeps its `\n` mask between pulls), where the base searched again from
  each line's start. On 1-byte lines it takes about what the plain byte loop takes (12.9
  against 12.0 a byte, baseline), and fewer from 5 bytes up.

## Cycles

Run on 2026-12-05 on the same host at a one-minute load of 2.1, `base` a `weir` built at
0f03e5e63 and `tip` one built at c752917bd (the round's master, `cargo build --release`):
`perf stat -e cycles:u` the same way, the runs of both `weir`s and every walk of a cell
interleaved, median of 3. The instruction tables of that run are the ones above, to 0.001 in
`find`'s 4096 cells.

Cycles per byte, baseline:

| walk | ending | 1 base | 1 tip | 5 base | 5 tip | 40 base | 40 tip | 80 base | 80 tip | 1024 base | 1024 tip | 65536 base | 65536 tip |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| lines | `\n` | 11.872 | 3.686 | 3.959 | 1.245 | 0.582 | 0.233 | 0.354 | 0.161 | 0.124 | 0.107 | 0.102 | 0.102 |
| lines | `\r\n` | 7.93 | 2.538 | 3.401 | 1.114 | 0.567 | 0.218 | 0.349 | 0.157 | 0.122 | 0.11 | 0.102 | 0.099 |
| plain | `\n` | 2.199 | 2.201 | 1.335 | 1.335 | 1.092 | 1.1 | 1.061 | 1.058 | 1.023 | 1.024 | 1.004 | 1.002 |
| plain | `\r\n` | 1.914 | 1.913 | 1.296 | 1.299 | 1.1 | 1.095 | 1.043 | 1.053 | 1.024 | 1.024 | 1.002 | 1.001 |
| before | `\n` | 11.873 | 12.292 | 3.96 | 4.099 | 0.581 | 0.601 | 0.354 | 0.381 | 0.123 | 0.125 | 0.101 | 0.102 |
| before | `\r\n` | 7.926 | 8.2 | 3.399 | 3.514 | 0.569 | 0.587 | 0.352 | 0.376 | 0.122 | 0.129 | 0.101 | 0.102 |

`find`, cycles per call by distance to the needle, baseline:

| walk | 0 base | 0 tip | 1 base | 1 tip | 4 base | 4 tip | 8 base | 8 tip | 16 base | 16 tip | 64 base | 64 tip | 4096 base | 4096 tip |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| find | 21.268 | 22.279 | 21.241 | 22.273 | 21.246 | 22.262 | 21.269 | 22.302 | 21.272 | 22.302 | 29.108 | 29.138 | 487.105 | 457.649 |

Cycles per byte, native:

| walk | ending | 1 base | 1 tip | 5 base | 5 tip | 40 base | 40 tip | 80 base | 80 tip | 1024 base | 1024 tip | 65536 base | 65536 tip |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| lines | `\n` | 10.265 | 2.684 | 3.425 | 0.961 | 0.5 | 0.183 | 0.295 | 0.11 | 0.072 | 0.062 | 0.062 | 0.061 |
| lines | `\r\n` | 6.852 | 1.937 | 2.931 | 0.881 | 0.49 | 0.168 | 0.286 | 0.109 | 0.073 | 0.059 | 0.061 | 0.06 |
| plain | `\n` | 2.235 | 2.236 | 1.347 | 1.388 | 1.083 | 1.079 | 1.31 | 1.311 | 1.027 | 1.027 | 1.002 | 1.002 |
| plain | `\r\n` | 1.504 | 1.509 | 1.218 | 1.218 | 1.072 | 1.073 | 1.038 | 1.038 | 1.023 | 1.023 | 1.002 | 1.002 |
| before | `\n` | 10.29 | 10.126 | 3.422 | 3.377 | 0.501 | 0.496 | 0.288 | 0.269 | 0.071 | 0.069 | 0.058 | 0.058 |
| before | `\r\n` | 6.851 | 6.751 | 2.934 | 2.893 | 0.489 | 0.484 | 0.285 | 0.266 | 0.071 | 0.071 | 0.058 | 0.061 |

`find`, cycles per call by distance to the needle, native:

| walk | 0 base | 0 tip | 1 base | 1 tip | 4 base | 4 tip | 8 base | 8 tip | 16 base | 16 tip | 64 base | 64 tip | 4096 base | 4096 tip |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| find | 20.009 | 20.13 | 19.999 | 20.118 | 20.003 | 20.119 | 20.024 | 20.14 | 20.026 | 20.14 | 22.054 | 22.382 | 282.999 | 285.505 |

- `lines` takes 3.1 to 3.8 times fewer cycles a byte on 1- and 5-byte lines, 2.2 (baseline) and
  2.6 to 2.7 (native) times fewer on 80-byte lines, 10% to 19% fewer on 1024-byte lines, and
  the same on 65536-byte ones: the gain in cycles is larger than the gain in instructions at
  every length below a block.
- A `find` that ends within 16 bytes costs one cycle more a call at the baseline (22.3 against
  21.3) with one instruction fewer, and the `before` walk, which calls it once a line, 3% to 8%
  more a byte on lines up to 80 bytes; native, 0.1 cycle more a call. Not explained.
- `weir check lines.weir` in that run: 354.8 M instructions with `base`, 400.1 M with `tip`.
  That is the whole round, and nearly all of it is `std::debug`, which a program naming
  `unwrap` or `expect` loads since `Result`'s show their error (a `weir` with that change alone,
  another build profile: 440.3 M to 489.3 M).

## `find`'s first probe, measured and not kept

At 198e3fdd9 `find` loaded 16 bytes before its first block, the blocks starting 16 bytes on after
a miss. Its rows against the base (same host and method; `tip` is 198e3fdd9):

| build | 0..8 base | 0..8 tip | 16 base | 16 tip | 64 base | 64 tip | 4096 base | 4096 tip |
|---|---|---|---|---|---|---|---|---|
| baseline | 41.0 | 23.0 | 41.0 | 51.001 | 64.001 | 51.001 | 1513.042 | 1500.042 |
| native | 27.0 | 22.0 | 27.0 | 38.001 | 37.001 | 38.001 | 667.042 | 668.036 |

A needle 16 to 63 bytes away paid the probe and a whole block, and so did the interpreter:
tests/std/float_parse.weir's largest test, whose 16- to 40-byte fields go through `split` and so
`find`, took 772 630 steps where the base took 772 445. That row may not get worse, so `find` is
the base's.

## `weir check`

User instructions of `weir check`, median of seven runs, `measure` builds of 0f03e5e63 and the
branch (the last three rows at c85c178ff, whose std differs only in three comment lines); one
build's runs spread about ±0.3%:

| program | base | tip |
|---|---|---|
| `bench/lines/lines.weir` | 337 434 646 | 339 189 919 (+0.52%) |
| three lines: `for l in lines(b"a\nb")` | 136 777 013 | 137 226 115 (+0.33%) |
| `aoc2026/day03.weir` (an outside user's, `lines`) | 2 069 048 637 | 2 070 328 395 (+0.06%) |
| `aoc2026/day04.weir` (likewise) | 1 725 964 958 | 1 727 117 756 (+0.07%) |
| `use std::bytes::{trim}`, `trim` only | 121 270 498 | 121 535 975 (+0.22%) |

A program that loads `std::bytes` scans its source and `std::scan`'s, which this change made
longer (`FindAll`): the last row, which calls nothing this change touched, costs 0.27 M more, and
that is most of what the others gain. The cursor's own body was written against `weir check`'s
cost: its first form, a block loop in `Lines::next` with facts relating the `\n`, the line's start
and the view's length, cost 39 M instructions more in the three-line program, and a `pub fn`
answering a block's offset and mask still 13 M; `FindAll::next`, whose `.iface` entry a program's
check reads instead of its body, `range` and the base's `\r` strip brought it to the figures above.

## The interpreter

Steps a line of `for l in lines(…)`, from the least `--max-fuel` of `weir run` (bisected) over
programs of 20 and 40 lines of `a`s each ending `\n`, with and without the walk, so the
building of the input cancels: ((walk 40 − build 40) − (walk 20 − build 20)) / 20. `base` is
0f03e5e63; "before the review" is 12dee21bc's cursor with `FindAll`'s end fixed (a dev build:
steps do not depend on the build profile, the branch's dev and `measure` builds agreed on every
row they share); `branch` is
the branch, whose `FindAll::next` compares whole blocks with the vector's own `simd_eq` rather
than through `Block::load` and `Block::eq` (the same machine code, two interpreter calls fewer a
block; the native tables above did not move, `weir check` reads its `.iface` entry, not its body).

| line length | base | branch before the review | branch |
|---|---|---|---|
| 1 | 157.25 | 87.05 (-44.6%) | 86.45 (-45.0%) |
| 5 | 116 | 89 (-23.3%) | 87.8 (-24.3%) |
| 20 | 116 | 105 (-9.5%) | 100.8 (-13.1%) |
| 31 | 116 | 113 (-2.6%) | 107 (-7.8%) |
| 40 | 116 | 122 (+5.2%) | 114.2 (-1.6%) |
| 50 | 116 | 131 (+12.9%) | 121.4 (+4.7%) |
| 58 | 116 | 136.5 (+17.7%) | 125.7 (+8.4%) |
| 62 | 116 | 143.5 (+23.7%) | 131.5 (+13.4%) |
| 63 | 116 | 143 (+23.3%) | 131 (+12.9%) |
| 64 | 153 | 142.5 (-6.9%) | 130.5 (-14.7%) |
| 65 | 153 | 145.4 (-5.0%) | 132.8 (-13.2%) |
| 100 | 153 | 166.8 (+9.0%) | 147.6 (-3.5%) |
| 126 | 153 | 181.5 (+18.6%) | 157.5 (+2.9%) |
| 127 | 153 | 181 (+18.3%) | 157 (+2.6%) |
| 128 | 190 | 180.5 (-5.0%) | 156.5 (-17.6%) |
| 200 | 227 | 224.7 (-1.0%) | 186.9 (-17.7%) |

The base's cursor costs the same for every line that fits one block with its `\n` (one `find`,
one block load) and one more load per further 64 bytes. The branch's loads each block once, so
below about 40 bytes, where a block holds two lines or more, it wins; it also wins just past a
block (64, 65, 128 bytes), where the base's `find`, starting at the line, loads a second block
for the `\n` while the branch's loads about one a line. From 50 to 63 bytes each line still needs
its own block load in both, and what is left is the branch's own work per line: the call of
`FindAll::next` with its mask update, then `range` cutting the line, against `split_once`'s call
of `find`. 62 and 63 bytes, a line and its `\n` filling one block, are the worst, 13% above the
base; 126 and 127 bytes are the same case two blocks long, 3% above. Every native row is faster.

The tests/std programs that pull lines, least fuel, base against the branch:

| program | base | branch |
|---|---|---|
| tests/std/bytes_split.weir | 26 347 | 25 316 |
| tests/std/lend_lines.weir (now lines_iter.weir) | 19 241 | 16 190 |
| tests/std/regex_long.weir | 412 424 | 412 148 |
| tests/std/float_parse.weir, `main` | 299 161 | 298 806 |
| tests/std/float_parse.weir, largest test | 772 445 | 772 290 |
