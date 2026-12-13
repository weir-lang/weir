# std::regex against the regex crate: results

What the bench is and how it measures: README.md. Instructions are user space, per haystack byte (thousands per compile for `compile`): a run of `n` rounds less a run of one, over `n − 1`, each program pinned to one cpu.

## 2026-12-12, round r14010's close: master at 408eeb36b's std::regex against its base 66b8033a2

The round's work on `std::regex`, each step in the repository's history: a lazy DFA with one 2 MiB cache cleared by regex-automata's policy, stepping four bytes a round over plain next states, its start states read through a table of the byte before, and a run of match transitions walked in a loop of its own; a decoding DFA beside a Unicode word boundary, where the crate's DFA quits and hands the search to its Pike VM; a one-pass DFA for capture groups; literal sets searched by up to three places a round, by Teddy where the places leave candidates common, and case-insensitive literals by pairs of case-folded places; `Matches::count` counting where matches end, with no reverse search; and every search installed once under `with Widest`, so a default build runs at the widest of x86-64-v3, x86-64-v2 and the baseline the CPU has.

- Instructions: `bench/regex/run.sh` at 408eeb36b, the merge of the round's last wave before its formatting and test-only commits (std/ is the same at master `df8acea4d`), AMD Ryzen 9 5950X, Linux 7.3.7-2-cachyos, pinned to cpu 12; one-minute load 5.72 at the start, so the script measured no wall time. Rust, crates, perf and workloads as in the run of 2026-12-01. Every benchmark printed rebar's count on both sides in both configurations; spreads are 0.0% but `ucd-compile`'s (0.2% and 0.1% on the crate's side) and `context` native's (0.1%, the crate's).
- The base's ratio: instructions at 66b8033a2 as the quiet host below counted them (the same, to the hundredth, as the run of 2026-12-01's ratios).
- Wall time: a quiet Intel Core Ultra X7 358H (4 P-cores, 8 E-cores, 4 LP E-cores; AVX2, no AVX-512), Linux 7.3.8-1-cachyos, `performance` governor, the programs on cpu 2, a P-core, with no other work on the host (its non-idle time under 6% over 5 s before each table, 0–1% at every gate); `run.sh` from each commit's own tree, at the base, at grep-perf `45b455c78` (the round's waves 1 and 2) and at r14010-permatch `b33a920c4` (wave 3's dense-regex work); MB/s, compiles a second for `compile`; the crate's column as the grep-perf run measured it (it moves 1–3% between runs). The round's last wave (cheaper compiles, Teddy groups for case-insensitive sets, an anchored find from the forward DFA alone) came after this host's run.

Instructions per haystack byte (thousands per compile for `compile`), then wall time:

### CPU=baseline

| benchmark | model | weir instr | rust instr | weir/rust | weir/rust at 66b8033a2 | weir MB/s at 66b8033a2 | grep-perf | permatch | rust MB/s |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| literal-en | count | 0.279 | 0.596 | 0.47 | 1.69 | 26745 | 48758 | 52119 | 39668 |
| literal-casei-ru | count | 1.096 | 1.685 | 0.65 | 3.51 | 4240 | 14864 | 15065 | 8935 |
| alternate-en | count | 1.180 | 1.323 | 0.89 | 5.02 | 5116 | 14762 | 15263 | 11511 |
| alternate-casei-ru | count | 3.836 | 5.729 | 0.67 | 48.31 | 109 | 2451 | 2507 | 1448 |
| date-ascii | count-spans | 88.887 | 115.195 | 0.77 | 3.08 | 57 | 181 | 176 | 145 |
| date-compile-unicode | compile | 16155.296 k | 77442.106 k | 0.21 | 1.77 | 113 | 287 | 275 | 180 |
| url | count-spans | 66.454 | 197.578 | 0.34 | 12.31 | 9 | 261 | 269 | 98 |
| ucd-parse-line | grep-captures | 43.717 | 54.412 | 0.80 | 37.97 | 14 | 507 | 516 | 395 |
| ucd-compile | compile | 171.718 k | 502.786 k | 0.34 | 0.34 | 106623 | 52833 | 49948 | 30723 |
| words-all-russian | count-spans | 51.829 | 933.381 | 0.06 | 2.07 | 16 | 265 | 259 | 23 |
| words-long-english | count-spans | 7.651 | 8.292 | 0.92 | 3.12 | 450 | 866 | 859 | 899 |
| letters-ru | count | 11.446 | 12.862 | 0.89 | 687.51 | 2 | 687 | 668 | 668 |
| context | count | 72.281 | 164.456 | 0.44 | 7.78 | 20 | 242 | 239 | 99 |
| no-match | count-spans | 0.196 | 0.313 | 0.63 | 2.80 | 34638 | 65010 | 63400 | 47128 |

### CPU=native

| benchmark | model | weir instr | rust instr | weir/rust | weir/rust at 66b8033a2 | weir MB/s at 66b8033a2 | grep-perf | permatch | rust MB/s |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| literal-en | count | 0.277 | 0.491 | 0.56 | 1.58 | 27646 | 48957 | 51535 | 32002 |
| literal-casei-ru | count | 1.083 | 1.678 | 0.65 | 1.72 | 6565 | 14791 | 14946 | 9301 |
| alternate-en | count | 1.167 | 1.321 | 0.88 | 1.68 | 10230 | 14701 | 14106 | 12507 |
| alternate-casei-ru | count | 3.826 | 5.649 | 0.68 | 47.70 | 98 | 2386 | 2429 | 1449 |
| date-ascii | count-spans | 85.036 | 113.819 | 0.75 | 3.14 | 55 | 177 | 172 | 142 |
| date-compile-unicode | compile | 15753.748 k | 76991.737 k | 0.20 | 1.78 | 118 | 288 | 279 | 172 |
| url | count-spans | 65.442 | 196.531 | 0.33 | 12.42 | 9 | 262 | 253 | 95 |
| ucd-parse-line | grep-captures | 41.783 | 59.490 | 0.70 | 33.09 | 14 | 511 | 522 | 342 |
| ucd-compile | compile | 168.521 k | 486.677 k | 0.35 | 0.36 | 106514 | 54010 | 50033 | 30008 |
| words-all-russian | count-spans | 49.753 | 926.541 | 0.05 | 2.11 | 16 | 274 | 270 | 22 |
| words-long-english | count-spans | 7.631 | 8.285 | 0.92 | 3.12 | 450 | 867 | 858 | 899 |
| letters-ru | count | 11.432 | 12.792 | 0.89 | 695.00 | 2 | 682 | 644 | 679 |
| context | count | 72.425 | 163.639 | 0.44 | 7.90 | 20 | 237 | 240 | 92 |
| no-match | count-spans | 0.196 | 0.313 | 0.63 | 2.10 | 35785 | 65119 | 77355 | 46997 |

| program | weir bytes | rust bytes |
|---|---:|---:|
| baseline | 807200 | 2745480 |
| native | 600712 | 2758184 |

`std::regex` now executes fewer instructions than the crate on all fourteen workloads at both builds, from 0.05 (`words-all-russian`, where the crate's DFA quits on every byte past ASCII and its Pike VM runs, 881 instructions a byte alone) to 0.92 (`words-long-english`). In time on the quiet host it was faster on twelve at grep-perf and permatch: `words-long-english` ran at 0.96 of the crate's speed at both builds (7.6 against 8.3 instructions a byte at a lower IPC), and `letters-ru` level (687 against 668 MB/s at the baseline, 682 against 679 native). `ucd-compile` took 0.50 of the base's compiles a second there (106,623 to 52,833 at the baseline) while executing about as many instructions: glibc's malloc mapped and unmapped each compile's large blocks once a round; the native runtime now starts malloc at its adaptive ceiling (`M_MMAP_THRESHOLD` 32 MiB), after this host's run.

### Against bgrep and ripgrep: bench/grep's `wgrep`

wgrep (the package `wgrep/`) is a grep written in Weir over `std::regex` and `std::fs` (bench/grep/README.md). Its output is the same as ripgrep's on every case below, sorted and hashed. bgrep is Blood's grep, its x86-64-v3 release.

On the quiet Intel host, the Linux 6.12 tree (86,618 files, 1.48 GB, warm cache), ripgrep 16.0.0 and bgrep 0.1.6: wall ms, the median of 15 with the tools interleaved and output piped to `wc -c` on another core; "÷" is wgrep over the better of the other two. wgrep is the `--target-cpu native` build of r14010-permatch for `regex-dense` and of grep-perf otherwise (the builds differ by under 1% elsewhere).

| case | one thread: rg | bgrep 0.1.6 | wgrep | ÷ | 4 P-cores: rg | bgrep 0.1.6 | wgrep | ÷ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| literal | 327.4 | 295.0 | 262.0 | 0.89 | 100.0 | 83.9 | 77.8 | 0.93 |
| no-match | 330.5 | 277.1 | 258.5 | 0.93 | 99.2 | 79.8 | 77.7 | 0.97 |
| count | 330.2 | 289.0 | 260.8 | 0.90 | 101.9 | 84.1 | 76.8 | 0.91 |
| alternation | 371.2 | 345.8 | 304.8 | 0.88 | 114.4 | 106.5 | 90.4 | 0.85 |
| case-insensitive | 418.6 | 309.0 | 323.2 | 1.05 | 123.7 | 92.0 | 98.0 | 1.07 |
| regex | 341.1 | 288.5 | 265.1 | 0.92 | 115.1 | 84.6 | 80.7 | 0.95 |
| regex-dense | 1153.5 | 762.1 | 523.5 | 0.69 | 403.9 | 224.8 | 157.0 | 0.70 |
| files | 50.4 | 36.9 | 29.2 | 0.79 | 24.4 | 10.8 | 10.7 | 0.99 |

Every tool spends most of its cycles in the kernel on a source tree (wgrep 937 M of 1,213 M on the literal search at one thread); wgrep has the fewest user and kernel cycles of the three. The two losses there, `-i spinlock_t` and the bgrep page's `fn |struct |enum `, were closed by the round's last wave and measured against bgrep 0.1.7 on the Ryzen host, shared with other work (hyperfine medians, ms; wgrep at e906c7394 `--target-cpu native`):

| case | rg | bgrep 0.1.7 | wgrep | ÷ bgrep |
|---|---:|---:|---:|---:|
| linux/fs (2,480 files) `fn \|struct \|enum `, one thread | 36.1 | 26.1 | 22.5 | 0.86 |
| Linux tree `fn \|struct \|enum `, one thread | 804 | 635 | 541 | 0.85 |
| Linux tree `fn \|struct \|enum `, 4 cores | 242 | 200 | 167 | 0.84 |
| linux/fs `-i spinlock_t`, one thread | 20.2 | 13.95 | 14.41 | 1.03 |
| Linux tree `-i spinlock_t`, one thread | 538 | 439 | 415 | 0.95 |
| Linux tree `-i spinlock_t`, 4 cores | 158 | 131 | 127 | 0.97 |

linux/fs `-i spinlock_t` at one thread is the one row not won: in four interleaved runs at the wave's tip, 12.61–13.74 ms against bgrep's 12.32–13.53, parity.

A single 1.32 GB file (every `.c` and `.h` of the Linux tree), one thread: wgrep maps a named file of 1 MiB or more since the last wave, as ripgrep does, where bgrep reads it. On the Ryzen host (load 8.6–13, so spreads are wide), hyperfine medians in ms, wgrep at 2433e3c0c `--target-cpu native`:

| case | rg | bgrep 0.1.7 | wgrep |
|---|---:|---:|---:|
| literal `fn ` | 80.0 | 105.1 | 88.9 |
| no-match | 71.8 | 91.3 | 77.0 |
| `-c fn ` | 66.8 | 85.0 | 77.8 |
| `TODO\|FIXME\|XXX` | 89.9 | 159.4 | 108.4 |
| `-i spinlock_t` | 118.3 | 120.0 | 117.9 |
| `\w+_probe\(` | 80.3 | 101.7 | 82.5 |
| `-c \w+\(` | 958.7 | 616.1 | 321.7 |

wgrep is faster than bgrep 0.1.7 on every case of the file, and ripgrep stays ahead on the literal cases (its search, not the copy, bounds it there). On the quiet Intel host before the map, wgrep read the file and was bound by the page-cache copy (77 ms of its 106.7 ms literal search; 37 ms for a populated map and one `memchr`).

### Why the crate's rows are what they are

- `words-all-russian`: regex-automata 0.4.19's lazy DFA quits on every byte past ASCII when the pattern has a Unicode word boundary (its look-behind is one bit a byte, `is_from_word`), `Core::search` hands the rest to `search_nofail`, and the bounded backtracker takes a span only within 256 KB of visited bits, so the crate runs its Pike VM (881 instructions a byte alone). The haystack's 51 three-byte characters (€ 26, — 15) among 53,438 of two cost std's decoding DFA 4% of the row.
- `context`: the crate's Pike VM alone (no lazy DFA, no prefilter) runs 632 instructions a byte; its lazy DFA is what keeps it at 164.
- `letters-ru` and every `count` row: the crate's `find_iter(..).count()` never computes a match's start (`meta::FindMatches::count` iterates half matches), and `Matches::count` does the same.
- On the Ryzen 9 5950X a 32-byte aligned and unaligned load of the same aligned data run at the same rate in the pair search's round (0.0461 and 0.0476 cycles a byte), while an unaligned load that splits cache lines costs 10–17%; the pair search's rounds start where the first stream's loads are aligned.

## 2026-12-11, one literal searched 128 bytes a round, against its base 66b8033a2

`Lits::find_pair`, the search for a pattern that is one literal (and the prefilter of one whose matches all start with it), now reads its two probed bytes as two streams of one length and tests 128 candidate starts a round with no bounds test inside the round: four 32-byte windows a stream, `(x ^ b0) | (y ^ b1)` zero where both bytes are, the four combined by a lane-wise unsigned minimum and tested by one compare and one mask; the exact masks are taken only on a hit, and the last starts, fewer than 128, go 64 at a time as before. The loop it replaces tested, for each of its two 64-byte loads, whether the load ran past the haystack (`Block::load` or `Block::load_tail`), and the call left in the loop body made LLVM keep both needle vectors and a loop counter on the stack: about 35 instructions a 64-byte block where the work is about 12. Its answers are tested by tests/std/regex_literal.weir (every length to 300, every position, decoys; tests/native.rs `regex_long_native` runs it whole).

`run.sh` before this summed one line of `perf stat` output; a hybrid Intel CPU prints one per core type, the one the pinned program does not run on `<not counted>`, and the script failed. It now sums the counted lines (`counted`).

- Host: Intel Core Ultra X7 358H (4 P-cores at 4.7–4.8 GHz, 8 E-cores, 4 LP E-cores; AVX2, no AVX-512; 48 KiB L1d and 3 MiB L2 a P-core), Linux 7.3.8-1-cachyos, `performance` profile; the programs on cpu 0, a P-core. Load 4.05 at the base run's start, so its wall time was not measured, and 2.92 at the new run's.
- weir: release builds of 66b8033a2 (scratch worktree) and of 66b8033a2 with this change. Rust, crates, perf and hyperfine as the run below prints.

Instructions per byte at the host CPU, base then new; the other twelve rows moved by 1.4% at most (`alternate-en` 2.220 to 2.252, `literal-casei-ru` 2.900 to 2.932, both through `Lits::find_sets`, which did not change: [INFERENCE] code placement in `Lits::find`, into which LLVM inlines both searches):

| benchmark | weir base | weir new | rust | weir/rust base | weir/rust new | weir MB/s new | rust MB/s |
|---|---:|---:|---:|---:|---:|---:|---:|
| literal-en | 0.780 | 0.324 | 0.493 | 1.58 | 0.66 | 43235 | 31003 |
| no-match | 0.657 | 0.188 | 0.313 | 2.10 | 0.60 | 63235 | 46976 |

At the baseline build (SSE2, where the crate still detects AVX2 at run time) `literal-en` went from 1.007 to 0.654 instructions a byte (1.69× to 1.10× the crate's) and `no-match` from 0.875 to 0.493 (2.80× to 1.58×); in time `literal-en` takes 1.08× the crate's and `no-match` 0.95×.

### The ceiling, and what is left of it

The haystacks (899 KB and 595 KB) stay in a P-core's L2 across rounds, so a round is bounded by what the core issues and by the L2. Measured on cpu 0 with C kernels compiled by gcc 16.2.1 `-O3 -mavx2` (a probe under the session's scratch, not committed), in bytes a core cycle at 4.65 GHz:

| bound | B/cycle | GB/s |
|---|---:|---:|
| reading the haystack once, aligned (L2 to L1) | 28.9 | 135 |
| the pair's loads alone: each byte read twice, at two offsets, half the 32-byte loads crossing a line | 15.4 | 72 |
| the 128-byte round in C, its first stream's loads aligned | 14.0–14.4 | 65–67 |
| the same round in C, unaligned, at every haystack shift 0–28 | 11.7–12.1 | 54–56 |
| the round in a single mask domain (each byte loaded once, both bytes compared, the second mask shifted): four masks a 64-byte block, at about 1.5 masks a cycle | 13.0 | 60 |
| std's new search, `no-match` (no candidate) | 14.0 | 65 |
| std's new search, `literal-en` with its 513 matches; the same haystack with a literal that never matches (517 candidates) | 10.2; 12.2 | 47; 57 |
| the crate, `literal-en`; `no-match` | 7.5; 10.2 | 35; 47 |

Per cycle the P-core issued 2.0 `vpcmpeqb`, about 1.5 `vpmovmskb`, 4.0 `vpand` and about 3 32-byte loads (register-only loops of each, timed by the TSC and scaled by `perf`'s cycle count). The pair needs two compares a 32-byte window where a one-byte search needs one; the round moves that work to XORs, ORs and minimums and leaves one compare and one mask a 128 bytes. With no candidate the search runs at 91% of what the pair's loads allow. What `literal-en` loses beyond that is per candidate, about 19 cycles each (the mispredicted branch and the verification), and per match about 27 more (`Matches::next`, `Regex::find_at` and `Lits::find` set up again from the match's end). Reading each byte once at the pair's speed needs a mask register to shift (AVX-512's `vpcmpeqb` into `k`), which this host lacks; aligning the first stream, worth 15% to 18% to the C round, needs a byte view's address, which safe Weir does not give.

### CPU=baseline

| benchmark | model | bytes | n | weir instr | rust instr | weir/rust | weir spread | rust spread | weir MB/s | rust MB/s | count |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| literal-en | count | 899232 | 500 | 0.654 | 0.596 | 1.10 | 0.0% | 0.0% | 33850 | 36535 | 513 both |
| literal-casei-ru | count | 1570556 | 100 | 5.885 | 1.685 | 3.49 | 0.0% | 0.0% | 3762 | 8409 | 746 both |
| alternate-en | count | 899232 | 200 | 6.604 | 1.323 | 4.99 | 0.0% | 0.0% | 4300 | 11356 | 714 both |
| alternate-casei-ru | count | 1570556 | 20 | 277.060 | 5.729 | 48.36 | 0.0% | 0.0% | 96 | 1381 | 971 both |
| date-ascii | count-spans | 268796 | 10 | 354.454 | 115.197 | 3.08 | 0.0% | 0.0% | 51 | 132 | 111817 both |
| date-compile-unicode | compile | 18 | 10 | 136648.635 k | 77118.346 k | 1.77 | 0.0% | 0.0% | 112 | 165 | 5 both |
| url | count-spans | 7384531 | 2 | 2431.931 | 197.583 | 12.31 | 0.0% | 0.0% | 9 | 95 | 234965 both |
| ucd-parse-line | grep-captures | 1913704 | 3 | 2066.004 | 54.412 | 37.97 | 0.0% | 0.0% | 14 | 352 | 558784 both |
| ucd-compile | compile | 80 | 400 | 172.831 k | 502.485 k | 0.34 | 0.0% | 0.3% | 92674 | 28875 | 1 both |
| words-all-russian | count-spans | 123942 | 5 | 1859.803 | 898.920 | 2.07 | 0.0% | 0.0% | 15 | 22 | 107391 both |
| words-long-english | count-spans | 76401 | 300 | 25.834 | 8.292 | 3.12 | 0.0% | 0.0% | 450 | 883 | 839 both |
| letters-ru | count | 248919 | 10 | 8842.743 | 12.862 | 687.51 | 0.0% | 0.0% | 2 | 661 | 3475 both |
| context | count | 7384531 | 3 | 1279.043 | 164.447 | 7.78 | 0.0% | 0.0% | 19 | 96 | 53 both |
| no-match | count-spans | 594933 | 1000 | 0.493 | 0.313 | 1.58 | 0.0% | 0.0% | 47497 | 45343 | 0 both |

### CPU=native

| benchmark | model | bytes | n | weir instr | rust instr | weir/rust | weir spread | rust spread | weir MB/s | rust MB/s | count |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| literal-en | count | 899232 | 500 | 0.324 | 0.493 | 0.66 | 0.0% | 0.0% | 43235 | 31003 | 513 both |
| literal-casei-ru | count | 1570556 | 100 | 2.932 | 1.685 | 1.74 | 0.0% | 0.0% | 6085 | 8847 | 746 both |
| alternate-en | count | 899232 | 200 | 2.252 | 1.323 | 1.70 | 0.0% | 0.0% | 9869 | 11846 | 714 both |
| alternate-casei-ru | count | 1570556 | 20 | 273.602 | 5.735 | 47.71 | 0.0% | 0.0% | 94 | 1428 | 971 both |
| date-ascii | count-spans | 268796 | 10 | 357.364 | 113.978 | 3.14 | 0.0% | 0.0% | 54 | 133 | 111817 both |
| date-compile-unicode | compile | 18 | 10 | 136348.372 k | 76631.665 k | 1.78 | 0.0% | 0.0% | 110 | 174 | 5 both |
| url | count-spans | 7384531 | 2 | 2448.286 | 197.183 | 12.42 | 0.0% | 0.0% | 9 | 96 | 234965 both |
| ucd-parse-line | grep-captures | 1913704 | 3 | 2005.419 | 60.596 | 33.09 | 0.0% | 0.0% | 14 | 337 | 558784 both |
| ucd-compile | compile | 80 | 400 | 173.506 k | 486.990 k | 0.36 | 0.0% | 0.1% | 104069 | 29898 | 1 both |
| words-all-russian | count-spans | 123942 | 5 | 1879.655 | 892.260 | 2.11 | 0.0% | 0.0% | 16 | 22 | 107391 both |
| words-long-english | count-spans | 76401 | 300 | 25.839 | 8.286 | 3.12 | 0.0% | 0.0% | 445 | 882 | 839 both |
| letters-ru | count | 248919 | 10 | 8900.133 | 12.806 | 695.00 | 0.0% | 0.0% | 2 | 684 | 3475 both |
| context | count | 7384531 | 3 | 1296.784 | 164.127 | 7.90 | 0.0% | 0.0% | 20 | 94 | 53 both |
| no-match | count-spans | 594933 | 1000 | 0.188 | 0.313 | 0.60 | 0.0% | 0.0% | 63235 | 46976 | 0 both |

Instructions are per haystack byte, and thousands per compile (`k`) for `compile`, whose wall-time cells are compiles per second.

| program | weir bytes | rust bytes |
|---|---:|---:|
| baseline | 512512 | 2792408 |
| native | 512512 | 2802200 |

## 2026-12-01, master 3e6c8fcf0, instructions and wall time

`bench/regex/run.sh` (as fixed in 542ad604c) with `WEIR` a release build of 3e6c8fcf0, the programs on cpu 0. Its output follows as it printed it.

- Host: AMD Ryzen 9 5950X (16 cores, 32 threads), Linux 7.3.6-3-cachyos; one-minute load 1.13 at the start.
- weir: a release build of 3e6c8fcf0 (`weir 0.1.0`), clang 23.1.5. Rust: rustc 1.101.0-nightly (3e92e1a2d 2026-11-01), cargo's `--release` profile; regex 1.13.2, regex-automata 0.4.19, regex-syntax 0.8.12, aho-corasick 1.1.5, memchr 2.8.3 (`rust/Cargo.lock`, default features). perf 7.3.6-1, hyperfine 2.0.0.
- Workloads: rebar 463d00f31887e84c38467805b9e3122c314b9521. Every benchmark printed rebar's count on both sides, in both configurations.
- Instructions: `perf stat -e instructions:u` of n rounds less one round, over n − 1, per haystack byte (thousands per compile for `compile`); median of 3 runs, spread = (max − min) / median: 0.0% for every cell but the twin's `ucd-compile` (0.1% at the baseline, 0.2% at the host CPU).
- Wall time: hyperfine medians of 10 runs after 2 warm-ups, n rounds less one, as MB/s of haystack (compiles per second for `compile`), printed as whole numbers, so the slowest rows carry their rounding (`letters-ru`'s 2 MB/s lies between 1.5 and 2.5).
- The run of 2026-11-30 on the base 0604ababd (load 17.37, instructions only) gave every instruction ratio below the same to the hundredth but `letters-ru` at the host CPU (676.56 there); std/regex.weir did not change between the two commits.

### CPU=baseline

| benchmark | model | bytes | n | weir instr | rust instr | weir/rust | weir spread | rust spread | weir MB/s | rust MB/s | count |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| literal-en | count | 899232 | 500 | 1.007 | 0.596 | 1.69 | 0.0% | 0.0% | 22467 | 38756 | 513 both |
| literal-casei-ru | count | 1570556 | 100 | 5.907 | 1.685 | 3.51 | 0.0% | 0.0% | 3128 | 8169 | 746 both |
| alternate-en | count | 899232 | 200 | 6.635 | 1.323 | 5.02 | 0.0% | 0.0% | 3626 | 13283 | 714 both |
| alternate-casei-ru | count | 1570556 | 20 | 276.714 | 5.729 | 48.30 | 0.0% | 0.0% | 83 | 1518 | 971 both |
| date-ascii | count-spans | 268796 | 10 | 353.061 | 115.196 | 3.06 | 0.0% | 0.0% | 48 | 119 | 111817 both |
| date-compile-unicode | compile | 18 | 10 | 138525.278 k | 77439.537 k | 1.79 | 0.0% | 0.0% | 123 | 154 | 5 both |
| url | count-spans | 7384531 | 2 | 2443.339 | 197.578 | 12.37 | 0.0% | 0.0% | 8 | 74 | 234965 both |
| ucd-parse-line | grep-captures | 1913704 | 3 | 2070.183 | 54.412 | 38.05 | 0.0% | 0.0% | 9 | 320 | 558784 both |
| ucd-compile | compile | 80 | 400 | 177.145 k | 503.236 k | 0.35 | 0.0% | 0.1% | 90526 | 25212 | 1 both |
| words-all-russian | count-spans | 123942 | 5 | 1842.640 | 933.381 | 1.97 | 0.0% | 0.0% | 12 | 17 | 107391 both |
| words-long-english | count-spans | 76401 | 300 | 25.827 | 8.292 | 3.11 | 0.0% | 0.0% | 413 | 761 | 839 both |
| letters-ru | count | 248919 | 10 | 8957.831 | 12.862 | 696.46 | 0.0% | 0.0% | 2 | 599 | 3475 both |
| context | count | 7384531 | 3 | 1292.079 | 164.453 | 7.86 | 0.0% | 0.0% | 15 | 79 | 53 both |
| no-match | count-spans | 594933 | 1000 | 0.875 | 0.313 | 2.80 | 0.0% | 0.0% | 29171 | 71361 | 0 both |

### CPU=native

| benchmark | model | bytes | n | weir instr | rust instr | weir/rust | weir spread | rust spread | weir MB/s | rust MB/s | count |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| literal-en | count | 899232 | 500 | 0.780 | 0.491 | 1.59 | 0.0% | 0.0% | 27128 | 40044 | 513 both |
| literal-casei-ru | count | 1570556 | 100 | 2.904 | 1.678 | 1.73 | 0.0% | 0.0% | 5885 | 8134 | 746 both |
| alternate-en | count | 899232 | 200 | 2.216 | 1.321 | 1.68 | 0.0% | 0.0% | 9672 | 13148 | 714 both |
| alternate-casei-ru | count | 1570556 | 20 | 273.596 | 5.649 | 48.43 | 0.0% | 0.0% | 86 | 1526 | 971 both |
| date-ascii | count-spans | 268796 | 10 | 357.526 | 113.819 | 3.14 | 0.0% | 0.0% | 48 | 119 | 111817 both |
| date-compile-unicode | compile | 18 | 10 | 136610.288 k | 76991.683 k | 1.77 | 0.0% | 0.0% | 123 | 153 | 5 both |
| url | count-spans | 7384531 | 2 | 2461.793 | 196.532 | 12.53 | 0.0% | 0.0% | 8 | 74 | 234965 both |
| ucd-parse-line | grep-captures | 1913704 | 3 | 1949.501 | 59.490 | 32.77 | 0.0% | 0.0% | 8 | 291 | 558784 both |
| ucd-compile | compile | 80 | 400 | 177.972 k | 487.441 k | 0.37 | 0.0% | 0.2% | 90920 | 24797 | 1 both |
| words-all-russian | count-spans | 123942 | 5 | 1842.794 | 926.542 | 1.99 | 0.0% | 0.0% | 12 | 17 | 107391 both |
| words-long-english | count-spans | 76401 | 300 | 26.828 | 8.285 | 3.24 | 0.0% | 0.0% | 414 | 758 | 839 both |
| letters-ru | count | 248919 | 10 | 8654.579 | 12.793 | 676.51 | 0.0% | 0.0% | 2 | 594 | 3475 both |
| context | count | 7384531 | 3 | 1309.169 | 163.603 | 8.00 | 0.0% | 0.0% | 15 | 81 | 53 both |
| no-match | count-spans | 594933 | 1000 | 0.657 | 0.313 | 2.10 | 0.0% | 0.0% | 35982 | 70808 | 0 both |

Instructions are per haystack byte, and thousands per compile (`k`) for `compile`, whose wall-time cells are compiles per second.

| program | weir bytes | rust bytes |
|---|---:|---:|
| baseline | 504328 | 2745480 |
| native | 508424 | 2758184 |

Weir executes fewer instructions than the crate on one benchmark of fourteen: compiling the UnicodeData line parser (0.35× at the baseline, 0.37× at the host CPU). On every other one it executes more. At the host CPU: 1.6× to 2.1× on the literal and no-match rows, 1.8× to 3.2× on the word, date and compile rows, 8× to 48× on four (`context`, `url`, `ucd-parse-line`, `alternate-casei-ru`), and 677× on `\p{L}{8,13}`. The default build costs the literal rows most: without `--target-cpu`, `std::regex`'s literal search runs on SSE2 and `literal-casei-ru` goes from 1.73× to 3.51×, `alternate-en` from 1.68× to 5.02×. The crate's rows move less between the two builds (within 3% on eleven of fourteen; `literal-en` −18%, `ucd-parse-line` +9%, `ucd-compile` −3.1%), since memchr and aho-corasick's Teddy pick AVX2 when they first run [INFERENCE: from those crates' run-time detection, not traced here]. That is the roadmap's known issue on vector code at the default build: std's callers do not pick by CPU. The profiles below were taken on the base 0604ababd, whose instruction counts these match.

In wall time (the crate's MB/s over Weir's: how many times as long Weir takes), at the host CPU: Weir compiles the UnicodeData line parser 3.7 times as fast (90,920 against 24,797 compiles a second); it takes 1.4× to 2.0× on the literal and no-match rows, 1.2× to 2.5× on the word, date and compile rows, 5.4× to 36× on the same four (`context` 5.4×, `url` 9.3×, `alternate-casei-ru` 18×, `ucd-parse-line` 36×), and 297× on `\p{L}{8,13}` (594 against 2 MB/s). At the default build the literal rows take 1.7× (`literal-en`), 2.6× (`literal-casei-ru`) and 3.7× (`alternate-en`).

Where the two ratios disagree by more than 1.3×, Weir's loss in time is the smaller one, at the host CPU: `letters-ru` 677× in instructions against 297× in time, `alternate-casei-ru` 48× against 18×, `url` 12.5× against 9.3×, `context` 8.0× against 5.4×, `words-long-english` 3.2× against 1.8×, `words-all-russian` 2.0× against 1.4×, `date-compile-unicode` 1.8× against 1.2×, and `ucd-compile` 0.37× against 0.27×; at the baseline also `literal-casei-ru` 3.5× against 2.6× and `alternate-en` 5.0× against 3.7×. On the other rows (`literal-en`, the host CPU's `literal-casei-ru` and `alternate-en`, `date-ascii`, `ucd-parse-line`, `no-match`) they agree within 1.3×. So the instruction ratios, the only evidence before this run, overstate Weir's loss in time on most of the rows where it is large.

### The largest loss: `letters-ru`, `\p{L}{8,13}` over Russian text

    weir build -O -g -o prof/weir bench/regex/regex.weir     # base 0604ababd
    perf record -e instructions:u ./prof/weir count 3 prep/letters-ru.pat prep/letters-ru.hay
    perf report --no-children --stdio

92.2% of the instructions are in `Dfa::compute` and 6.2% in `Dfa::intern`, both building lazy-DFA transitions; the search loops (`find_fwd` 0.7%, `find_rev` 0.6%) are the rest. A copy of std/regex.weir built as a local module with counters added (a probe under the round's scratch, not committed) counted, in one round over the 248,919 bytes, 763 transitions computed by the forward DFA and 50,073 by the reverse one, whose cache was cleared 327 times. The reverse NFA has 16,630 states (the forward 4,033; regex-automata's reverse NFA for the same pattern, built as `meta` builds it, has 16,052), its byte classes make a 107-column row, and std's fixed 64 KiB of transitions per DFA hold 153 states of it: a reverse search, run back from each match's end over at most 13 letters of two bytes, needs more states than that, so the cache fills, is cleared, and the next transitions are computed again, about 40,000 instructions each (the closure over kernels of a large NFA). regex-automata's hybrid reverse DFA, measured the same way, used 754 KB of its 2 MiB cache and never cleared it. Raising std's budget to 2 MiB in the probe (`DFA_TRANS_BYTES`, and the 1,024-state cap to 65,536) cut the row only 36%, to 5,727 instructions a byte: the cache was then still cleared 99 times a round, now when the kernel store (`kcap`, four entries a state plus one per NFA state) filled. So the loss is the DFA cache's sizing, both its transition budget and its kernel store, not the search loop.

### The other large losses, by profile (baseline build, one round)

- `alternate-casei-ru` (48×): 96% in `Lits::find`. Its literal search probes up to three byte positions of each candidate 64 bytes at a time, then checks each candidate against every literal of the set in turn (`Lits::at`); case folding makes the set of the five Cyrillic names large, and [INFERENCE] the probed bytes, UTF-8 lead bytes among them, pass at most positions of Russian text. rebar's analysis of this group credits the crate's speed to Teddy, which verifies candidates by buckets of literals. The host-CPU build does not change it (273.6 against 276.7).
- `ucd-parse-line` (33× to 38×): 94% in the Pike VM (`closure` 68.6%, `pike_step` 25.0%). Every line matches, and every match's groups go through the Pike VM; the crate answers an anchored pattern's groups with its one-pass DFA.
- `url` (12×): 81% in `Dfa::compute`, the forward DFA's cache cleared 2,467 times a round (cap 184 states), the same sizing as `letters-ru`.
- `context` (8×): 94% in the Pike VM (`closure` 52.8%, `pike_step` 41.1%): the forward DFA, its cache cleared 156 times a round, gives way to the Pike VM by the 10-bytes-per-state rule. rebar's analysis of this group says the crate's lazy DFA clears its cache here too, but slowly enough to stay in use, with a 2 MiB cache against std's 64 KiB of transitions.

## What this does not show

- Wall time beyond one quiet run: each MB/s cell is hyperfine's median of 10 runs on one cpu at load 1.13, with no spread printed, and its whole-number rounding matters on the slowest rows (2 to 15 MB/s).
- Other hosts. One AMD Zen 3 machine with AVX2 and no AVX-512; the crate's run-time CPU detection and std's build-time choice would split differently elsewhere.
- Every class of rebar. Fourteen benchmarks, chosen across rebar's curated classes; the multi-pattern ones have no `std::regex` counterpart and are not here, and rebar's other several hundred are not run.
- Latency of one search. Every model here repeats searches over a large haystack or a compile; a program that matches one short string a few times is dominated by what each search sets up, which `compile` and `grep` touch only partly.
- Memory. Neither side's peak memory or cache size was recorded beyond the probe above.
- The regex crate's best case. The twin uses the crate's defaults; `regex-automata` directly, a `RegexSet`, or a tuned cache would do better on some rows.
