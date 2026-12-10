# Kernel results

Each Weir program has a Rust twin with the same algorithm and data layout. One build flag differs between the sides: `weir build -O` passes clang `-falign-loops=64`, and the Rust twins are built without it (rustc keeps LLVM's default loop alignment). The passes below this one are the history, newest first; the second of them was taken on a loaded host and its cycle columns are not a measurement.

## Release pass at a348fd881 (2026-11-28; three passes)

Master a348fd881 (`cargo build --release --locked`, `RUSTC_WRAPPER=`, not incremental; `weir build -O` with clang 23.1.5), Rust twins with rustc 1.101.0-nightly 3e92e1a2d 2026-11-01 (cargo 31d3246e0; the `kernels` crate has no dependencies), Linux 7.3.6-3-cachyos, `performance` governor. `bash bench/kernels/run.sh` three times, one-minute load 3.5, 2.4 and 0.9 at the start (rule 32's gate of 4), nothing else of the round running. A third pass was run because `ring_audio`'s ratio differed by 0.07 between the first two (its Rust twin's time moved 184 → 199 ms; the 2026-11-05 passes spread 0.92–0.98). The table is pass 1; the ratio column gives all three.

| kernel | weir ms | rust ms | weir/rust (passes 1, 2, 3) | weir Minstr | rust Minstr | weir Mcyc | rust Mcyc |
|---|---|---|---|---|---|---|---|
| arena_parse | 130.5 | 162.4 | 0.80, 0.81, 0.81 | 1130 | 1358 | 622 | 767 |
| ring_audio | 180.8 | 184.2 | 0.98, 0.91, 0.98 | 5400 | 5392 | 858 | 869 |
| hash_insert | 360.2 | 377.7 | 0.95, 0.96, 0.97 | 1798 | 1987 | 1730 | 1807 |
| hash_map | 64.7 | 86.4 | 0.75, 0.75, 0.75 | 585 | 515 | 259 | 340 |
| text_fmt | 49.4 | 72.7 | 0.68, 0.68, 0.66 | 758 | 1291 | 232 | 339 |
| byte_hist | 83.1 | 83.1 | 1.00, 1.00, 1.00 | 984 | 984 | 395 | 396 |

Against 2026-11-08 every ratio is level or lower (`ring_audio` 0.95 then, 0.91–0.98 now); Weir's instructions rose on `arena_parse` (1106 → 1130 M) and `hash_map` (571 → 585 M) with cycles flat or lower (624 → 622, 292 → 259), and fell on `text_fmt` (772 → 758). `byte_hist` (added since) is level with Rust.

## Quiet-host pass, 2026-11-08

Master f99de6d6 (loop alignment `-falign-loops=64` under `-O`, two-digit decimal formatting), `bash bench/kernels/run.sh`, one-minute load 2.9–3.0 during the run (rule 32's gate of 4 met; `just deep` was in its quiet stage). Hyperfine medians of 15 runs after 3 warmups; user instructions and cycles in millions; Weir binaries run with `WEIR_RT=--report`.

| kernel | weir ms | rust ms | weir/rust | weir Minstr | rust Minstr | weir Mcyc | rust Mcyc |
|---|---|---|---|---|---|---|---|
| arena_parse | 138.1 | 170.4 | 0.81 | 1106 | 1358 | 624 | 773 |
| ring_audio | 192.0 | 203.0 | 0.95 | 5400 | 5392 | 861 | 910 |
| hash_insert | 378.0 | 393.0 | 0.96 | 1798 | 1987 | 1731 | 1805 |
| hash_map | 74.9 | 93.4 | 0.80 | 571 | 515 | 292 | 341 |
| text_fmt | 54.6 | 78.3 | 0.70 | 772 | 1291 | 237 | 340 |

`ring_audio` is back at 861 Mcyc from 1061 (decision 4400's layout fix); `text_fmt` went from 1.50× to 0.70× Rust's wall time (4401). The alignment padding's instructions (+40 M on `arena_parse`, +32 M on `hash_map`) cost `arena_parse` no cycles (624 against 623 before) and `hash_map` about 2–8% of its cycles against the loaded passes' 270–286, within those passes' spread; decision 4400's fallback (aligning only the program's functions) is not needed on this evidence.

## Earlier 2026-11-08 pass, on a loaded host (superseded by the pass above)

The host never came below load 20 during this session (other agents' builds and suites: load 34–45 during the counts below), so the cycle columns below are not a measurement under rule 32; the instruction counts do not depend on load. AMD Ryzen 9 5950X (`amd-pstate-epp`, `powersave` governor with `balance_performance`, not the `performance` of the 2026-11-05 pass), Linux 7.3.1, clang 23.1.4, rustc 1.101.0-nightly 3e92e1a2d. `perf stat -e instructions:u,cycles:u -r 5` pinned (`taskset -c 2`), two interleaved rounds, user space, in millions; base is `weir` at master 9b10fa7e, the branch is perf-kernels. `run.sh` was not run: its hyperfine wall times at that load would not mean anything. The 2026-11-05 table below stays the reference for wall time and cycles until an idle-host pass.

| kernel | base instr | branch instr | Rust instr | base Mcyc (two rounds) | branch Mcyc | Rust Mcyc |
|---|---:|---:|---:|---|---|---|
| arena_parse | 1065.5 | 1106.3 | 1357.7 | 678 / 643 | 684 / 719 | 822 / 903 |
| ring_audio | 5384.3 | 5400.3 | 5392.4 | 2108 / 1064 | 1267 / 888 | 1496 / 1471 |
| hash_insert | 1798.0 | 1798.0 | 1987.1 | 2344 / 1762 | 2709 / 1903 | 2251 / 1885 |
| hash_map | 539.0 | 570.5 | 514.9 | 424 / 300 | 333 / 311 | 380 / 469 |
| text_fmt | 2217.6 | 764.0 | 1290.8 | 526 (load 4.4) | 245 / 379 | 340 / 355 |

**ring_audio (decision 4400).** Same 5384M instructions as on 2026-11-05 and more cycles: 1058M against 857M for 8207c83d's binary, measured back to back at load 4.4 (03:05) with the same kernel source (8207c83d's `weir` on today's source: 870M). The vector loop is byte-identical; only its address moved. It is 98 bytes, 16-byte aligned by LLVM's default; at 8207c83d it started at 0x00 mod 64 (two 64-byte fetch windows), on master at 0x20 (three windows), Rust's at 0x10 (two). `main` sits at the same offset in `.text` in both binaries (`.text` + 0x250); `.text` starts after `.plt`, which grew from 84 to 102 entries (0x540 → 0x660 bytes) as the runtime imported more libc functions, moving every program address by 0x120 (0x20 mod 64). Bisected over first-parent commits by `main`'s address: the first move is 60eec547 (merge of launch-fs, `rt_dev.c` +473 lines), and later merges moved it again. Change: `weir build -O` compiles the program's IR with `-falign-loops=64` (`compile_llvm`; the cached runtime objects keep the default, as aligning theirs too added 8–9% to a binary's text, the program's alone 0.1–0.7%). The loop now starts on a 64-byte boundary whatever precedes it: 888M cycles in the quieter round against base 1064M and 8207c83d's 870M. Cost: the padding executes where a loop is entered by falling through, +16M instructions here (two per period), +40.8M (+3.8%) on arena_parse and +31.5M (+5.8%) on hash_map; whether those cost cycles needs the idle-host pass.

**text_fmt (decision 4401).** Profile of the base binary: 77% in `main` (the inlined `Display for i64`: one digit a step, a `%` and a `/` each, a guard per digit, then `push_valid`'s byte-at-a-time `push` loop, which kept its capacity test per byte), 22% in a non-inlined `push_str` doing the same per byte. Changes in std: `push_decimal` writes two digits a step from a 200-byte pair table (Rust's `DEC_DIGITS_LUT`, itoa's technique) backward into a 21-byte stack buffer, the sign there too, then appends it with one copy; `String::push_str` and `push_valid` append through the new `Buf<u8>::extend_from_str` / `extend_from_bytes`, one `reserve` then a store loop with `len` written once, which LLVM turns into `memcpy` (a 2-byte store for `k=` and `, `, now inlined). 2217.6M → 764.0M instructions (0.59× Rust's 1290.8M); cycles 526M (base, load 4.4) → 245–379M against Rust's 340–355M at load 35–42. `Display`'s output is unchanged (tests/std/int_display.weir covers every digit count, `u64::MAX`, `i64::MIN`). Rust's remaining instructions are `core::fmt`'s `Arguments`, `pad_integral` and the `dyn Write` call.

## 2026-11-05 pass

2026-11-05, idle host: load average 0.14–0.96 across the three passes, nothing else running. AMD Ryzen 9 5950X (`performance` governor), Linux 7.3.1, clang 23.1.4 (`/usr/bin/clang` through `WEIR_CLANG`, no compiler cache), rustc 1.101.0-nightly (3e92e1a2d 2026-11-01, the repository's pin), `weir` at 8207c83d, every binary rebuilt. `bench/kernels/run.sh`: hyperfine medians of 15 runs after 3 warmups; instructions and cycles are user space, in millions. Three passes; the table is the third, and the weir/rust ratios of all three were 0.79, 0.92–0.98, 0.97 and 0.76–0.78. Counter cells below that are not from `run.sh` are `perf stat -r 5` pinned to one CPU (`taskset -c 2`), which repeat within 0.6%.

| kernel | weir ms | rust ms | weir/rust | weir Minstr | rust Minstr | weir Mcyc | rust Mcyc |
|---|---|---|---|---|---|---|---|
| arena_parse | 130.3 | 164.3 | 0.79 | 1065 | 1358 | 611 | 769 |
| ring_audio | 183.8 | 190.0 | 0.97 | 5384 | 5392 | 858 | 889 |
| hash_insert | 367.7 | 378.8 | 0.97 | 1798 | 1987 | 1748 | 1801 |
| hash_map | 66.3 | 85.2 | 0.78 | 525 | 505 | 271 | 336 |

Against the 2026-10-28 pass below: ring_audio's Rust cycles vary between passes (877–925M) where Weir's hold at 858M. hash_insert went from 0.94× to 0.97×: Weir's instructions are unchanged (1798.2M) and its cycles rose about 3% (pinned, `perf stat -r 5`: 1741M against 1692M; Rust 1798M against 1807M), not traced. hash_map runs 525.3M instructions against decision 3866's 520.6M at equal cycles (pinned: 274M; Rust 505.4M / 340M), a change since 9dcfe15c not traced.

### 2026-10-28 pass

2026-10-28 (evening), idle host: load average 0.4–2.9 throughout, nothing else running. AMD Ryzen 9 5950X (`performance` governor), Linux 7.2.9, clang 23.1.1 (`/usr/bin/clang` through `WEIR_CLANG`, no compiler cache), rustc 1.101.0-nightly (0abfedbc7 2026-10-02, the repository's pin), `weir` at 11d48774. `bench/kernels/run.sh`: hyperfine medians of 15 runs after 3 warmups; instructions and cycles are user space, in millions. Four passes; the table is the second, and the weir/rust ratios of all four were 0.79–0.80, 0.96–1.03, 0.94–0.95 and 1.54–1.60.

| kernel | weir ms | rust ms | weir/rust | weir Minstr | rust Minstr | weir Mcyc | rust Mcyc |
|---|---|---|---|---|---|---|---|
| arena_parse | 130.7 | 164.5 | 0.79 | 1065 | 1358 | 612 | 771 |
| ring_audio | 194.0 | 198.0 | 0.98 | 5392 | 5392 | 900 | 926 |
| hash_insert | 360.2 | 383.2 | 0.94 | 1798 | 1987 | 1692 | 1807 |
| hash_map | 138.2 | 89.8 | 1.54 | 506 | 505 | 551 | 343 |

The hash_map row is std's map before decision 1800, which changed its layout; its section below has the measurements since.

**The Rust twins' build.** The earlier tables' Rust column was built with ThinLTO (their hash_insert 1903 M is the ThinLTO build's 1903.1 M): a config file's `[profile.release]` overrides a manifest's, so the user-wide `lto = "thin"` overrode `rust/Cargo.toml`'s `lto = false` until this repository's `.cargo/config.toml` (11d48774) set `lto = false` over it. `run.sh` now restates the manifest's keys in the environment, which overrides both. ThinLTO against the manifest's build, Rust side, instructions / cycles in millions: arena_parse 1357.6 / 768 against 1357.7 / 775, ring_audio 5392.3 / 895 against 5392.4 / 878, hash_insert 1903.1 / 1795 against 1987.1 / 1804, hash_map 505.2 / 342 against 505.2 / 342. Only hash_insert's instructions move (−4.2%); no cycle count moves beyond 2%. Weir's columns are unchanged since decision 950: 1065 / 5392 / 1798 / 506 M.

## hash_map: `std::map::HashMap` against Rust's (decisions 829, 900, 1800, 3866)

Added 2026-10-27 at 829.5M user instructions against Rust's 505.2M (1.64×). Decision 900 (2026-10-28) took std's map to 506.5M, 1.003× Rust's, by four changes to `std/map.weir`, each measured with `perf stat -e instructions:u -r 3` pinned by `taskset` (the counts repeat to within 0.01%) on a copy of the file imported as a local module, which runs exactly the instructions `use std::map` does:

| step | Weir Minstr | Δ |
|---|---|---|
| before | 829.5 | |
| `find`: the probe path as two counted loops (`home..n`, `0..home`) with an early `return`, so the facts prove every index and a probe is two loads, two compares and the loop's step | 681.6 | −147.9 |
| `insert`: grow when `len >= cap - cap / 4` (was saturating multiplies), count with `+%` | 644.3 | −37.3 |
| `grow`: re-place each entry at `vacant`, the first empty slot from its home, comparing no keys | 628.4 | −15.9 |
| `empties`: fill a table under the loop's own `len < cap` with `push_within_capacity`, which LLVM folds into the counted loop and then into one `memset` (`push`'s growth branch kept a test and two stores a slot in the loop) | 506.5 | −121.9 |
| Rust | 505.2 | |

Presized on both sides (`with_capacity(700000)`): 447.7M before, 260.5M after, Rust 293.4M. Cycles are still behind. In eight paired, pinned, interleaved rounds (load average 21) the map before decision 900 took 671–683M user cycles, after it 579–590M (−13.5%), Rust 353–378M: 1.61× Rust's. The difference is cache misses (44M L1d load misses against 15M): a probe loads a 24-byte slot of a 24 MiB table where SwissTable loads one byte of a 1 MiB control array and reads a bucket only on a 7-bit tag match, and every table is 24 bytes a slot of `memset` where hashbrown leaves its buckets unwritten. A prototype with a control-byte array beside the slots ran 519–531M cycles in the same rounds (0.89× this map, 1.44× Rust's; 24M L1d misses) at 550.0M instructions (+8.6%); it is decision 900's open item, a std layout decision. Storing only a variant's tag and fields (decision 902) would lose the `memset`: 524.0M.

Re-measured on the idle host (2026-10-28 evening; pinned, `perf stat -r 5`), user space, in millions:

| map | Weir instr | Rust instr | Weir cycles | Rust cycles | Weir L1d load misses | Rust L1d load misses | Weir branch misses | Rust branch misses |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| growing from empty (the kernel) | 506.5 | 505.2 | 550 | 342 | 44.3 | 15.8 | 7.34 | 1.20 |
| presized, `with_capacity(700000)` | 260.5 | 293.4 | 230 | 147 | 19.0 | 9.6 | 2.64 | 0.23 |

The cycle ratio is 1.61× growing and 1.57× presized, as at load 21. Besides the L1d misses, Weir mispredicts 6–11× as many branches. AMD IBS op sampling (40 runs, 979 mispredicted-branch samples in the binary) puts them on three branches, each a slot's `Empty` tag test: 69% on `find`'s probe loop (the branch mispredicts 31% of the times it retires), 17% on `grow`'s walk of the old table (`slots.pop()`'s `Full`/`Empty` match, 25%) and 14% on `vacant`'s probe loop as `grow` re-places entries (23%); the key compare beside the first never mispredicts, since nearly every key is fresh. Each is a data-dependent exit or arm: simulating one round under the map's policy (FNV-1a word hash, home in the low bits, grow at 3/4 load), an insert's probe examines 3.35 slots on average, 45.5% stop at the first slot and 19.5% go past four, and each round's growths walk 1.05M old slots, 3/4 full when walked. The probe lengths are what linear probing gives at load 0.375–0.75 under a uniform hash (an unsuccessful search at load α examines about ½(1 + 1/(1−α)²) slots), so the hash is not the cause. SwissTable tests 16 control bytes per step with one SIMD compare and exits on a non-zero empty mask, which at its loads is nearly always the first group: one predictable branch per insert. Its resize walks full buckets by bitmask, not by a branch per slot.

### Decision 1800: tag groups beside dense entries (2026-10-29)

Measured on the shared host while five other tracks built and tested (load average given per run; decision 1670's idle numbers above stay the reference for absolute cycles), unpinned, user space, in millions. Counters are `perf stat -e instructions:u,branch-misses:u,L1-dcache-load-misses:u,cycles:u -r 5`; cycles are also taken as the minimum and first quartile of 21 interleaved runs of every binary, the runs least disturbed by the load. "Presized" is the kernel with `HashMap::with_capacity(700000)` on both sides (`with_capacity_and_hasher` in Rust). Before the change (std at c2ebbd0d, load 93): instructions 506.47 against 505.17, branch misses 7.44 against 1.22, L1d load misses 31.35 against 15.67; `-r 5` cycles varied ±8% (4168M), so cycles come from the interleaved runs.

Three layouts were built and measured, in order:

1. **A tag array beside the slots**, as decision 900's open item proposed: one tag byte per slot (`0` empty, `0x80` with seven hash bits full), packed eight to a `u64` word in a `Buf<u64>` (the prelude has no `[u8; 8]` → `u64` load, and eight `Buf<u8>` reads need eight index facts), the `Slot<K, V>` table unchanged; `find` and `vacant` test a group of eight tags per word, `grow` walks the old tags by word. Growing / presized: 776.26 / 437.35 instructions, 1.51 / 0.35 branch misses (from 7.44 / 2.64), 22.24 / 11.99 L1d misses, and no cycle gain: 552–566 against 560–586 before (load 20–150), presized 342–353 against 282–292. The 24-byte slots are still `memset` and written per insert, `grow` still moves every entry through them, and the word arithmetic costs more instructions than the mispredictions it removes. This supersedes decision 900's prototype figure (0.89× cycles).
2. **Dense entries, two index buffers**: the entries in insertion order in a `Buf<Entry<K, V>>` (one-variant enum, 24 bytes), a `Buf<u64>` of tag words and a `Buf<usize>` of entry positions; `grow` re-indexes and moves no entry. 679.5 / 468.0 instructions, 0.92 / 0.36 branch misses; cycles 366 against Rust's 343 growing (load 20).
3. **Dense entries, one interleaved index table** (kept): a group is nine words, its tags word then its eight slots' entry positions, so a probe and the insert's two writes touch one place; the map keeps `mask` (groups − 1) and `limit` (3/4 of the slots) so the growth test is one compare. The source is `std/map.weir`.

Kept layout against Rust and the map before it (counters at load 125; interleaved cycles at load 116 → 79, minimum with first quartile in parentheses):

| map | Weir instr | Rust instr | Weir branch misses | Rust branch misses | Weir L1d misses | Rust L1d misses | Weir cycles | Rust cycles | cycle ratio | before: instr, branch misses, L1d, cycles, ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| growing (the kernel) | 617.03 | 505.17 | 0.89 | 1.20 | 23.27 | 15.79 | 354 (370) | 336 (346) | 1.05 (1.07) | 506.47, 7.34, 44.62, 536 (542), 1.60 (1.57) |
| presized | 379.34 | 293.38 | 0.32 | 0.24 | 9.56 | 9.64 | 167 (196) | 140 (154) | 1.19 (1.27) | 260.55, 2.64, 19.24, 240 (257), 1.71 (1.67) |

The cycle ratio falls from 1.60× to 1.05× growing and from 1.71× to 1.19× presized; branch misses fall 8.2× (below Rust's growing); L1d misses halve. Instructions rise to 1.22× Rust's growing and 1.29× presized, past the 1.10× the change aimed at. Per fresh insert the map runs about 90 instructions to Rust's 70 (the kernel's own loop, LCG and `%` are about 20 of each): the group test is scalar word arithmetic (an xor, a subtract and two `and`s for the tag matches, an `and`-not for the empty bytes, and the lowest mark's byte index as a multiply by `0x0001020304050607` and a shift) where hashbrown does `pcmpeqb`, `pmovmskb` and `bsf` on 16 bytes, and the kernel's loop, the map's two buffers and the probe's constants outnumber x86-64's registers, so the key, the table pointer and the tag are spilled and reloaded per insert. Growing re-indexes at about 43 instructions an entry (Rust's resize about 38 a bucket). Tried and not kept: `find` returning the group's tags word with the new tag already in it (+10M instructions); `llvm.cttz` in place of the multiply, on layout 2, by rewriting the IR through a `WEIR_CLANG` wrapper (−4.6M growing, +4.1M presized, since the lowest mark is still isolated first). A 16-byte group compare in the prelude is roadmap Known gaps.

### Decision 3866: a group of sixteen tags as one `Simd<u8, 16>` compare (2026-11-05)

`std/map.weir` with explicit SIMD: a `Buf<u8>` of tags (`0` empty, `0x80` with the hash's top seven bits full, as before) in aligned groups of sixteen beside a `Buf<u32>` of entry positions, both one slot per index; a probe loads a group as `Simd::<u8, 16>::load(tags, b)`, takes the tag matches as `simd_eq(splat(tag))` (tested with `any()` first, then walked by `first_set()`, a compared lane zeroed by `with_lane`) and the empty slots as `simd_eq(splat(0))`. Dense entries, no tombstones (backward shift by sixteen-slot group), growth at 3/4 and re-indexing without moving entries are unchanged, and so is every `pub` signature and `std/map.iface`. A group is named by its first slot, so `b = (h << 4) & (len - 16)`; the proved load's `b <= len - 16` test then folds away in LLVM. Positions are `u32`, so a table has at most 2^32 slots (3 · 2^30 entries); a larger one is asked of `Alloc` at `usize::MAX` slots and fails as running out of memory does.

Same host as the tables above (AMD Ryzen 9 5950X, `performance` governor), Linux 7.3.1, clang 23.1.4, rustc 1.101.0-nightly 3e92e1a2d (the repository's pin), load average 1.9–8.5 from other tracks. Before is the parent build (`weir` and std at 9dcfe15c). Counters: `perf stat -e instructions:u,cycles:u,branch-misses:u,L1-dcache-load-misses:u -r 5` pinned (`taskset -c 2`), user space, in millions; cycles: medians of 21 interleaved pinned runs of the six binaries, three rounds (load 1.9, 4.6, 7.4), each round's median given. "Presized" is the kernel with `with_capacity(700000)` on both sides.

| map | Weir instr | Rust instr | Weir branch misses | Rust branch misses | Weir L1d misses | Rust L1d misses | Weir cycles | Rust cycles | cycle ratio | before: instr, branch misses, L1d, cycles, ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| growing (the kernel) | 520.64 | 505.20 | 0.52 | 1.20 | 25.41 | 15.79 | 279.6 / 278.0 / 274.6 | 348.4 / 346.0 / 341.4 | 0.80 / 0.80 / 0.80 | 617.07, 0.89, 23.24, 376.6 / 380.0 / 364.2, 1.08 / 1.10 / 1.07 |
| presized | 332.02 | 293.41 | 0.24 | 0.24 | 10.71 | 9.64 | 147.9 / 148.1 / 143.8 | 150.0 / 148.3 / 144.4 | 0.99 / 1.00 / 1.00 | 379.38, 0.32, 9.54, 180.4 / 180.4 / 170.2, 1.20 / 1.22 / 1.18 |

Cycles fall 24–27% growing and 16–18% presized: the map is now 0.80× Rust's cycles growing and level with it presized, where it was 1.08× and 1.20× in the same rounds. Instructions fall from 1.22× Rust's to 1.03× growing and from 1.29× to 1.13× presized. Wall time (`run.sh`'s hyperfine, median of 15 after 3 warmups, load 3.5): growing 87.1 → 67.4 ms against Rust's 87.1, presized 41.4 → 33.2 ms against 34.0. L1d misses rise 9–12%: the tags and the positions are two buffers, so an insert touches two lines where the interleaved group touched one. The growing kernel gains most because a table is 5 bytes a slot (was 9), so each `grow` fills and walks less memory, and the re-indexing loop is `and`, `movdqu`, `pcmpeqb`, `pmovmskb`, `test`, `tzcnt` per group.

The probe loop at `-O` (presized kernel, `find` inlined into `insert`): fifteen instructions per group passed over with no matching tag, the empty test and the loop's count included; the candidate walk (`hit`) runs only after `any()`:

```
2b50: and    %rcx,%rax              ; b = (b + 16) & last: the load's bound folded away
      movdqu 0x0(%r13,%rax,1),%xmm1 ; sixteen tags
      movdqa %xmm1,%xmm2
      pcmpeqb %xmm0,%xmm2           ; == splat(tag)
      pmovmskb %xmm2,%edi
      test   %edi,%edi              ; any()
      je     2be0
      ...                           ; hit: pcmpeqb, pmovmskb, tzcnt, the position and the key compared
2be0: pcmpeqb %xmm4,%xmm1           ; == splat(0)
      pmovmskb %xmm1,%edi
      test   %edi,%edi
      jne    2c2e                   ; tzcnt %edi,%ecx: the vacant slot
      inc    %rsi
      add    $0x10,%rax
      cmp    %rdx,%rsi
      jne    2b50
```

Tried and not kept (same code but for the change named; counters as above at load 2.0, cycles the medians of 11 interleaved runs right after the first round, where the kept map ran 279.6 / 147.9):

| variant | growing instr | presized instr | growing cycles | presized cycles |
|---|---:|---:|---:|---:|
| `usize` positions | 500.18 | 354.39 | 320.0 | 179.0 |
| no `any()` before the candidate walk | 535.65 | 355.96 | 282.5 | 147.7 |
| hashbrown's layout: a probe window at the home slot, unaligned, with the first group mirrored after the last so a load never wraps (insert and grow only; `remove` not ported) | 608.14 | 412.47 | 307.0 | 175.5 |

`usize` positions run fewer instructions but 14% and 21% more cycles: each table is 9 bytes a slot to `memset` and walk. The `any()` test costs no cycles and saves 15–24M instructions. Unaligned windows need a mirror store per insert and keep a bound test (`cmp`, `ja`) LLVM cannot fold, and a backward shift over overlapping windows has no group to stop at. The first port (a helper testing `16 <= len` and `b <= len - 16` per load, the group number kept beside a `mask` field, `usize` positions) ran 579.37 / 399.83 instructions. Two things the source works around: a `break` in an inner loop loses the facts of an `if` around the outer loop, so `16 <= len` did not reach the load until the candidate walk moved into a helper, `hit`, which leaves by `return`; and `with_lane` at a run-time lane goes through the stack (a 16-byte store, a byte store and a reload), only on a tag collision.

### Decision 3895: the candidate walks as bitmasks (2026-11-06)

`hit`, `unlink` and `rename` walked a group's candidates by `first_set()` on a fresh compare, then `with_lane(j, 0)`, which at a run-time lane goes through the stack (above). With decision 3882's `trailing_zeros` each takes the match mask once as `to_bits()` and walks it in a register: `j = bits.trailing_zeros()`, `bits &= bits - 1`. The probe loop's own path (`any()`, then the empty-slot `first_set()`) is unchanged. Measured on the `hash_map` kernel (inserts only) and on two extensions of it: 700000 `get`s of present keys and 700000 of absent ones after each round's inserts, and then 700000 `remove`s of every inserted key. `perf stat -e instructions:u,cycles:u -r 7`, pinned to CPU 2, load 0.04, user space, in millions; before is a copy of the base `std/map.weir` imported as a local module, which runs the instructions `use std::map` does; each pair printed the same checksum, and a second interleaved pass put every cycle count within 1%. The kept source, built into `weir`, ran the same instructions as the copy measured.

| workload | instr before | instr after | cycles before | cycles after |
|---|---:|---:|---:|---:|
| inserts (the kernel) | 525.1 | 521.2 | 273.0 | 262.8 |
| + hits and misses | 1118.9 | 1049.7 | 632.6 | 570.2 |
| + removes | 2592.8 | 2375.9 | 2338.0 | 1418.4 |

By phase, inserts take 3.7% fewer cycles, the lookups 15% fewer (360 → 307) and the removes half (1705 → 848): `unlink` walks every full lane of each group it shifts, up to sixteen stack round-trips a group. Branch misses (0.52 / 1.68 / 5.98) and L1d misses do not move; [INFERENCE] the cycles saved are the round-trips' store-to-load forwarding stalls.

### Decision 4331: keyed rapidhash for `std::cmp::Hasher` (2026-11-07)

`Hasher` went from FNV-1a (one `imul` a word) to rapidhash's fast in-memory hasher (research/stdlib.md §3.1): two words to a 128-bit sponge, folded by a 64×64→128 multiply. The Rust twin of `hash_map` moved with it, from the same FNV-1a to the same rapidhash written out for `u64` writes (its outcome and the crate's hashes agree), so the row stays like for like; `hash_insert` hashes with its own `%` and does not use `Hasher`. Measured on the shared host at load average 50–57 (another agent building), so only the counts below are taken: `perf stat -x, -e instructions:u,cycles:u,branch-misses:u -r 5`, pinned to CPU 5, user space, in millions; base is `weir` at d2279293 with its FNV twin. Instructions do not depend on load; the cycles at that load are not a measurement, and the wall-clock and cycle rows of `run.sh` behind the load gate (rule 32) are owed.

| binary | hasher | instr | branch misses |
|---|---|---:|---:|
| hash_map, Weir base | FNV-1a | 521.2 | 0.5 |
| hash_map, Weir | rapidhash | 539.0 | 0.5 |
| hash_map, Rust base | FNV-1a | 505.2 | 1.2 |
| hash_map, Rust | rapidhash | 514.9 | 1.2 |
| hash_map, Rust | std's SipHash-1-3 `RandomState` (not kept) | 1378.6 | 1.2 |
| hash_insert, Weir base / Weir | none (`%`) | 1798.0 / 1798.0 | 26.5 / 26.5 |
| hash_insert, Rust | none (`%`) | 1987.1 | 26.5 |

Keying costs Weir +17.8M instructions on the kernel (+3.4%), Rust +9.7M (+1.9%); Weir's ratio to Rust goes from 1.032× to 1.047×. The difference is one instruction a hash: Weir's `mix` is `a *% b ^ mul_high(a, b)`, which LLVM selects as `imul` plus `mul` where Rust's `(a as u128) * (b as u128)` is one `mul` giving both halves (`objdump` of both kernels). LLVM does not merge a separate low multiply with a widening one inside a loop: Rust's own `wrapping_mul` beside a `u128` product compiles to the same `imul` plus `mul` (rustc 1.101 nightly, LLVM 23.1.1, checked). A built-in giving both halves (Rust's `widening_mul`, which needs a pair result Core W lacks) would remove it. What the cost buys: keys an attacker chooses no longer collide for every seed (`tests/std/hash_keyed.weir`: 64 keys of one FNV hash under every seed, 64 distinct hashes here), and SipHash, Rust's default against the same attack, runs 2.68× the instructions of rapidhash on this kernel.

### `std::deque`'s table fill (decision 1801)

Decision 1421 had already replaced `grow`'s `push(None)` with `buf_push_within_capacity` under the loop's own `len < cap` test, but the test stayed in the loop: LLVM cannot see that `reserve(cap - n)` left at least `cap` slots, so each new slot cost six instructions (the `None` tag and its zeroed payload, the test, the count). Measured with a program of 20 rounds of 1,000,000 `push_back`s from an empty `Deque<i64>`, with a `pop_front` after every third: 995.87M instructions, 0.011M branch misses, 17.12M L1d misses. Running the fill to the smaller of `cap` and the ring's capacity makes the test the counted loop's own, four instructions a slot: 955.87M instructions (−4.0%), branch misses and L1d misses unchanged, cycles 204 → 196 (minimum of 11 interleaved runs, load 30). It is no `memset`: `None` is `Option`'s second variant, tag 1.

```weir
use std::deque::{Deque};

fn main() -> i64 with Alloc, Free, Panic {
    let checksum: i64 = 0;
    for r in 0..20 {
        let d: Deque<i64> = Deque::new();
        for i in 0..1000000 {
            d.push_back(i);
            if i % 3 == 0 {
                match d.pop_front() {
                    Some(x) => checksum = checksum +% x,
                    None => (),
                }
            }
        };
        checksum = checksum +% d.len().wrap::<i64>();
        destroy d;
    };
    checksum
}
```

## Arena bump fit test (arena_parse, decisions 554, 950)

arena_parse went from 1065.5 M to 1100.4 M instructions at 4ca43e60 (2026-10-21; bisected over first-parent commits from ab5066d2, each `weir` built from its commit and the kernel built with it, `perf stat -e instructions:u -r 3` pinned). The only change in the kernel's optimised IR is the fit test of each node's bump: decision 554 made it `n <= end − cur`, which cannot wrap for a request past `PTRDIFF_MAX` as `cur + n <= end` can, and kept the null test on `cur`. On x86-64 the fast path became `mov`, `sub`, `cmp`, `jb`, `test`, `je`, then the bump's `lea` and store, where it was `lea`, `cmp`, `ja`, `test`, `je` and the store: two instructions more per node ([INFERENCE] about 17.5 M bumps a run). The runtime sets `cur` and `end` null together (`weir_rt_arena_init`, `weir_rt_arena_destroy`) and only `weir_rt_arena_refill` makes them non-null, so a chunkless arena already fails `n <= end − cur` (no room, `n` ≥ 8); decision 950 drops the null test and keeps the wrap-proof compare: 1100.4 M → 1065.5 M. User cycles, per-round ratios of paired, pinned, interleaved rounds (four series of 30–40 on two cores): new/old median 1.013–1.022, with `w.fn_eval`, byte-identical, 16 bytes earlier; built from the same IR with every function 64-byte and every non-fallthrough block 32-byte aligned (`-mllvm -align-all-functions=6 -align-all-nofallthru-blocks=5`), 0.993–0.996 (new faster in 26 of 40 rounds). The cycle difference is placement, as in decision 903.

## Retained arena chunks (arena_parse, decision 492)

Each round's arena gave its chunks back to malloc at its destroy; glibc trimmed the heap top and the next round faulted every page back in: 84,265 page faults and about 40 ms of kernel time per run, against Rust's 891 faults. A destroyed arena's chunks now go to the runtime's per-class free lists (powers of two from 4 KiB to 1 MiB, at most 32 MiB held), which the next refills of that class take before calling malloc. A chunk's size still follows from its arena's own refills, so every layout and allocation count is unchanged. arena_parse: 462 page faults, 1 ms of system time, 1065 M instructions as before.

## Dead box glue (arena_parse)

`destroy root` ran `Node`'s drop glue over the whole tree, about a third of the binary's cycles: a box's glue was emitted whenever its type held a box, though every box here is freed through its arena's `Free`, which releases nothing. Native lowering now emits a destroy (the glue call, its payload copy and its unwind check) only when it does something: a drop block, a release, an `Rc`, or a box whose `Free` is a heap's or a handler's (`FnBuilder::destroy_runs`). No event, output or allocation count changes. arena_parse: 1422 → 1066 M instructions, 1027 → 647 M user cycles.

## What moved the Weir side (decisions 440-442)

The Weir binaries before the round, with every change but `noalias` (built through a clang wrapper that strips it), and after:

| kernel | before ms | without noalias ms | after ms | before Minstr | without noalias Minstr | after Minstr |
|---|---|---|---|---|---|---|
| arena_parse | 401.9 | 258.8 | 251.8 | 1521 | 1474 | 1431 |
| ring_audio | 468.4 | 229.4 | 229.6 | 7352 | 5392 | 5392 |
| hash_insert | 366.6 | 358.4 | 358.4 | 1987 | 1798 | 1798 |

- **Raw element stride (decision 441).** `ptr_offset` stepped 8 bytes per scalar whatever its width, so a `Buf<i32>` used 8-byte slots and LLVM vectorized `render` into strided shuffles; element addresses and sizes now come from LLVM's own layout (`getelementptr T`). ring_audio 2.04× faster. hash_insert's `u64` slots were already 8 bytes; its 9.5% fewer instructions come from the same change, [INFERENCE] `getelementptr T` indexing folding into addressing modes where the explicit multiply did not.
- **Arena chunks (decision 442).** Every refill malloc'd a 4 KiB chunk and the arena freed them newest first, so glibc trimmed and regrew the heap top every round: 95,204 `brk` calls and 157 ms of system time. Chunks now double up to 1 MiB: 1,998 `brk`, 47 ms system.
- **`noalias` (decision 440).** On a `&mut` parameter. arena_parse: −2.9% instructions (`parse_num`'s `pos: &mut usize` against the byte view it reads); nothing measurable where LLVM already inlined the callee into the caller that owns the storage (ring_audio, hash_insert).

## `noalias readonly` on shared borrows (2026-10-22; tried, not kept)

Since R-Loan freezes what a live `&` reaches except interior-mutable storage, a thin `&T` parameter whose pointee holds none inline could be LLVM `noalias readonly`, as Rust's `&T` without `UnsafeCell` is. The predicate tried: after substitution, `T` is a scalar, `Str`, `Bytes[n]`, `Waker`, `Fd`, `Gen`, or a pointer (`Box`, a borrow, `Ref`, `Ptr`, `Rc`, whose target is not the pointee's bytes), or a struct or enum whose fields and payloads all are; `Atomic`, `Mutex`, region owners, queues, slot tables, budgets, closures, continuations and unresolved types disqualify. It marked `eval`'s `&Expr` (arena_parse) and `buf_get`/`buf_ref`'s `&Buf` (ring_audio, hash_insert). `cargo test --test native` passed (78 of 78). Result: the `-O` machine code of all three kernels is byte-identical with and without it (`objdump -d`, addresses stripped). LLVM already infers `readonly` on `eval`'s argument, and the `Buf` accessors are inlined, where the scopes only add `!noalias` metadata nothing uses. So the change was reverted. The machine was loaded by parallel builds while these ran, so wall time and cycles below are noise around identical binaries; instructions are exact. arena_parse's 1100 M, against 1065 M above, comes from changes made since, in both builds.

Without (three interleaved runs; ms, Minstr, Mcyc):

| kernel | weir ms | weir Minstr | weir Mcyc |
|---|---|---|---|
| arena_parse | 1137.1 / 297.9 / 1834.6 | 1100 / 1100 / 1100 | 878 / 842 / 1138 |
| ring_audio | 1512.8 / 781.7 / 1740.7 | 5392 / 5392 / 5392 | 1423 / 1444 / 1484 |
| hash_insert | 8228.6 / 4199.7 / 6617.0 | 1798 / 1798 / 1798 | 7679 / 6735 / 7551 |

With `noalias readonly`:

| kernel | weir ms | weir Minstr | weir Mcyc |
|---|---|---|---|
| arena_parse | 961.1 / 775.2 / 465.5 | 1100 / 1100 / 1100 | 909 / 856 / 835 |
| ring_audio | 1950.9 / 1075.4 / 464.7 | 5392 / 5392 / 5392 | 1504 / 1593 / 1487 |
| hash_insert | 13245.1 / 10236.2 / 1256.9 | 1798 / 1798 / 1798 | 9226 / 8753 / 3846 |

Superseded by decision 3867 (2026-11-05): that predicate counted `Ref` and `Rc` as plain pointers, which is unsound (a handle read out of the pointee writes it; the same held for `noalias` on `&mut`, which returned 202 against the interpreter's 205 on a cyclic `Ref`). With handles refused, `&mut` gets `noalias` and `&T` `noalias readonly`; the four kernels' machine code is byte-identical, and loops that do not vectorize gain (`step(out: &mut Buf<f64>, cfg: &Cfg)`: 1332 → 974 M instructions, 194.7 → 167.2 ms; numbers in decision 3867).

## Remaining differences

- **ring_audio: at parity (decision 903).** Both inner loops are vectorized the same way, with identical instruction counts (5392.18M against 5392.34M) until 2026-11-05, when the period loop became `for _ in 0..PERIODS` as the twin writes it: the counter's overflow check went, 5392.45M → 5384.45M (Rust 5392.35M; `perf stat -e instructions:u -r 5`, pinned), and user cycles stayed equal (858M before and after, medians of 10 interleaved pinned runs). On the idle host the four `run.sh` passes gave 1.03×, 0.98×, 1.01× and 0.96× wall time and 0.95–1.04× user cycles; on 2026-10-28 under load, eight paired, pinned, interleaved rounds put Weir at 0.74–1.16× Rust's user cycles per round, median 0.98×. The 1.17× of 2026-10-21 was that day's binary, whose hot loop landed badly relative to the fetch window: built with `-falign-loops=64` (through `WEIR_CLANG`), that Weir took 185.1 ms against Rust's 193.3 ms. Placement moves with unrelated code; nothing in the lowering differs.
- **hash_insert, 0.97× (0.94× on 2026-10-28): the table fill.** With no keys inserted (`KEYS = 0` in both), only the 60 fills of 2²⁰ zeros run: Weir 452M instructions / 86M cycles, Rust 515M / 156M ([INFERENCE] `Vec::push`'s capacity check stays in the loop where `buf_push`'s folds). The insert phase is then within 3% (1597M against 1642M cycles; idle host, pinned, 2026-10-28). L1d load misses (83.1M against 82.2M) and branch misses (26.49M against 26.48M) are level.
- **arena_parse, 0.79×.** Weir executes 0.78× Rust's instructions in 0.79× its user cycles, with 0.62× its L1 data misses (21.5M against 34.5M) and 0.98× its branch misses (14.6M against 15.0M); since decision 492 neither binary spends measurable time in the kernel (467 against 892 page faults). Leads in the optimized IR, not measured: `parse_num` stores `*pos` on every digit (the store is not sunk out of the loop), a `Num` node writes all three words of its enum layout where Rust writes two (writing only the tag and the field was tried in decision 902: −0.8% instructions, +2.0% cycles, not kept), and `digit` is a table lookup where Rust subtracts.

## ring_audio under `realtime` (decision 631)

`render` is now `with realtime`: surface `for` elaborates to Core W's counted loop (W-For), which performs no `diverge`. Built with `weir build -O`, the kernel executes the same user-space instructions as before the change and as Rust (`perf stat -e instructions:u -r 5`, 2026-10-22): 5,392.18 M before, 5,392.18 M after, Rust 5,392.34 M, a ratio of 1.00. Wall time was not comparable that day (load average near 200 on 32 threads; hyperfine medians varied ±30% between runs of one binary), so the table above stands for time.
