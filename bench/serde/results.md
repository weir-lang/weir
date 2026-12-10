# std::codec against serde: results

What the benchmark is and how it measures: README.md. Instructions are user space, per document, in millions: a run of `N` rounds less a run of one, over `N − 1` (`perf stat -e instructions:u,cycles:u -r 3`, means).

## 2026-11-21, round r9200 EncodePerfFin at 1468a0ee7 (`to_json` in one pass, growing its buffer in the clauses that grow; the binary writer's lost count stored only when something is lost): baseline and host CPU, instructions only

    cargo build --release
    taskset -c 5-6,21-22 bash m.sh   # run.sh's per-document method, Weir and Rust per op: (N rounds − 1 round)/(N − 1), perf stat -e instructions:u -r 3; WFLAGS="--target-cpu native" for the host CPU (the script is spikes/r9200-encodeperffin/m.sh)

Before is the section below's "after" (dd34cdc65); that section's baseline binaries, run again here, reproduce its canada and twitter `bin-encode` rows to the hundredth, and serde_json's and bincode's columns are its own (the Rust twin, rebuilt here, gave the same baseline numbers). Host AMD Ryzen 9 5950X shared with the round's other streams: instructions only. Byte identity: all three documents' `to_json` and `to_bytes` outputs are byte-identical to `serde_json::to_vec` and `bincode::serialize` (canada 1203993 and 448449 bytes, citm 500299 and 100474, twitter 477706 and 257705; `cmp` of each `json-write`/`bin-write` pair). Decode rows are unchanged to the hundredth at both builds (no decode code changed).

| input | op | baseline before | baseline after | serde | after/serde | native before | native after | serde | after/serde |
|---|---|---|---|---|---|---|---|---|---|
| canada | json-decode | 53.23 | 53.23 | 57.84 | 0.92 | 48.04 | 48.04 | 57.95 | 0.83 |
| canada | json-encode | 45.02 | 44.07 | 25.26 | 1.74 | 44.38 | 43.52 | 24.37 | 1.79 |
| canada | bin-encode | 1.23 | 1.23 | 1.07 | 1.15 | 1.02 | 1.02 | 1.07 | 0.95 |
| canada | bin-decode | 2.19 | 2.19 | 1.52 | 1.44 | 2.19 | 2.19 | 1.52 | 1.44 |
| citm_catalog | json-decode | 18.74 | 18.74 | 28.85 | 0.65 | 14.38 | 14.38 | 27.49 | 0.52 |
| citm_catalog | json-encode | 10.02 | 8.03 | 6.19 | 1.30 | 9.99 | 8.00 | 6.18 | 1.29 |
| citm_catalog | bin-encode | 0.42 | 0.36 | 0.36 | 1.00 | 0.41 | 0.35 | 0.36 | 0.97 |
| citm_catalog | bin-decode | 2.20 | 2.20 | 1.42 | 1.55 | 2.11 | 2.11 | 1.42 | 1.49 |
| twitter | json-decode | 11.51 | 11.51 | 11.41 | 1.01 | 7.27 | 7.27 | 11.08 | 0.66 |
| twitter | json-encode | 6.56 | 4.72 | 5.17 | 0.91 | 6.25 | 4.62 | 5.16 | 0.90 |
| twitter | bin-encode | 0.53 | 0.51 | 0.66 | 0.77 | 0.52 | 0.50 | 0.66 | 0.76 |
| twitter | bin-decode | 4.67 | 4.67 | 3.25 | 1.44 | 2.35 | 2.35 | 3.24 | 0.73 |

What moved. `JsonLen`, the pass that bounded the text, is gone: `Json`'s clauses for strings, names, floats, a `char`, a byte string and a sequence's or map's opening grow the buffer when its spare capacity is under what they write at their longest plus 64 bytes (a sequence's 16 an element), taking it out of the handler's state with `replace`, growing the local and putting it back, which R-Loan admits; punctuation, `null`, booleans and integers keep one capacity test and count what they could not write, and `to_json_in` writes a second pass only when that count is not 0. citm −20%, twitter −28%, canada −2%. The binary writer stores its lost count only when an op lost bytes (`if k != 0`): citm −14%, twitter −4%.

What did not move, and why. A clause that grows costs every op it is in: with the take-grow-put-back in every binary clause, `w.cl_Encode__std__codec__f32_encode` was no longer inlined into the derived loop (canada binary 3.63 M), and once kept out of line (the `grown` recursion) and inlined it still reloaded the buffer's fields after each store (1.47 M against 1.23): the sizing pass's buffer is a local whose fields LLVM keeps in registers (`perf annotate` of dd34cdc65's loop: no load of `len` or `cap` per op), a buffer reached through the handler's state is not. So `to_bytes` keeps `BinaryLen` (docs/research/serde.md §5 gap 7). Rows still missing their target: JSON canada 1.74× (float formatting: the ryu digit-output port, not started this round), citm 1.30× (its `perf annotate` split not taken this round), binary canada 1.15× (the base's write loop and sizing pass, unchanged; split not taken this round).

## 2026-11-21, round r9200 EncodePerf at dd34cdc65 (encoders append to a `Buf` in one write pass, sized by a pass that formats nothing): baseline and host CPU, instructions only

    cargo build --release
    WEIR=<this tree's weir> OUT=/var/tmp/r9200/EncodePerf/after/out taskset -c 5-6,21-22 bash bench/serde/run.sh
    WEIR=… OUT=… CPU=native taskset -c 5-6,21-22 bash bench/serde/run.sh

The before rows are the same two commands with the weir built at the stream's base 52d91f75b; they reproduce the 70d9fc585 section below to the hundredth. Host AMD Ryzen 9 5950X, shared with the round's other streams (load above `LOAD_MAX`): no wall time, no cycles. Toolchain and crates as below. All four runs exited 0: every (input, op) pair printed the Rust twin's outcome, and twitter's `to_json` (477706 bytes) and `to_bytes` (257705) stayed byte-identical to serde_json's and bincode's. Millions of user instructions per document; `serde` is serde_json for the JSON ops and bincode for the binary ones.

| input | op | baseline before | baseline after | serde | after/serde | native before | native after | serde | after/serde |
|---|---|---|---|---|---|---|---|---|---|
| canada | json-decode | 53.23 | 53.23 | 57.84 | 0.92 | 48.04 | 48.04 | 57.95 | 0.83 |
| canada | json-encode | 80.23 | 45.02 | 25.26 | 1.78 | 78.39 | 44.38 | 24.37 | 1.82 |
| canada | bin-encode | 1.69 | 1.23 | 1.07 | 1.15 | 1.31 | 1.02 | 1.07 | 0.95 |
| canada | bin-decode | 2.19 | 2.19 | 1.52 | 1.44 | 2.19 | 2.19 | 1.52 | 1.44 |
| citm_catalog | json-decode | 18.74 | 18.74 | 28.85 | 0.65 | 14.38 | 14.38 | 27.49 | 0.52 |
| citm_catalog | json-encode | 12.60 | 10.02 | 6.19 | 1.62 | 12.56 | 9.99 | 6.18 | 1.62 |
| citm_catalog | bin-encode | 0.68 | 0.42 | 0.36 | 1.17 | 0.66 | 0.41 | 0.36 | 1.14 |
| citm_catalog | bin-decode | 2.20 | 2.20 | 1.42 | 1.55 | 2.11 | 2.11 | 1.42 | 1.49 |
| twitter | json-decode | 11.54 | 11.51 | 11.41 | 1.01 | 7.30 | 7.27 | 11.08 | 0.66 |
| twitter | json-encode | 7.25 | 6.56 | 5.17 | 1.27 | 6.92 | 6.25 | 5.16 | 1.21 |
| twitter | bin-encode | 0.71 | 0.53 | 0.66 | 0.80 | 0.69 | 0.52 | 0.66 | 0.79 |
| twitter | bin-decode | 4.67 | 4.67 | 3.25 | 1.44 | 2.35 | 2.35 | 3.24 | 0.73 |

What moved. The measuring pass, which formatted every float and scanned every string, is a pass that adds widths (`BinaryLen`, exact) or a bound (`JsonLen`: exact but for a float, counted at 16 or 24 bytes), and the zero fill is gone: the writers append into the capacity the bound reserved, one capacity test per op. canada's JSON halves (80.23 → 45.02): each float is formatted once. Numbers are formatted forward into a 16- or 24-byte scratch array and appended with `Buf::try_extend_prefix`, a copy of the array's known length (two or three moves) where a copy of the digits' length was a `memcpy` call.

What is left, by row (docs/research/serde.md §5 has the gap log). Every JSON row still traverses the value twice, once to bound it: a handler cannot grow the buffer it writes (R-Loan, gap 1). The one-pass rows, measured by encoding into a buffer reused from round to round (`to_json_in` after `clear`, spikes/r9200-encodeperf/reuse-harness.patch, baseline): citm 7.95 (1.28× serde_json), twitter 4.51 (0.87×), canada 44.12. canada is float formatting: `Encode for f32` is 62–69% of the row (`perf record`), about 270 instructions a float against serde_json's whole row at 227 a float; reaching 1.2× needs a float writer at ryu's cost, not a change of pass. The binary rows at the baseline miss 1.1× by 4–7% (canada 1.15×, citm 1.17×): the write pass is a capacity test and a store per field, as bincode's is, and the remaining difference is the sizing traversal (twitter's binary row is 0.80×, canada's at the host CPU 0.95×).

## 2026-11-16, round r7400 at 70d9fc585 (the two-stage reader after its tuning pass, `Utf8View` and `copy_text`, the vector UTF-8 validator, one pass per number): baseline and host CPU, instructions only

    cargo build --release
    WEIR=<the build's weir> OUT=/var/tmp/r7400/final-out CPU=native taskset -c 12-15,28-31 bash bench/serde/run.sh
    WEIR=… OUT=… taskset -c 12-15,28-31 bash bench/serde/run.sh

The Weir binary is the round's merged tree with master (70d9fc585; std embedded). Host AMD Ryzen 9 5950X (Zen 3: AVX2, `pclmulqdq`, no AVX-512), shared with another round at a one-minute load of 16–22, above `LOAD_MAX` 4: no wall time, no cycles. `rustc 1.101.0-nightly (3e92e1a2d 2026-11-01)`, clang 23.1.4; crates bincode 1.3.3, serde 1.0.229, serde_json 1.0.154, simd-json 0.19.0, sonic-rs 0.5.11. Both runs exited 0: every (input, op) pair printed the Rust twin's outcome, twitter's `to_json` (477706 bytes) and `to_bytes` (257705) are byte-identical to serde_json's and bincode's, and simd-json's encodes differ from serde_json's where the 9bbfa8323 section says (an `f32` widened to `f64`).

Host CPU (`weir build -O --target-cpu native`; Rust with `RUSTFLAGS=-C target-cpu=native`):

| input | op | weir | serde | simd-json | sonic-rs | weir/serde | weir/simd-json | weir/sonic-rs |
|---|---|---|---|---|---|---|---|---|
| canada | json-decode | 48.04 | 57.95 | 49.99 | 71.42 | 0.83 | 0.96 | 0.67 |
| canada | json-encode | 78.39 | 24.37 | 46.48 | 26.32 | 3.22 | 1.69 | 2.98 |
| canada | bin-encode | 1.31 | 1.07 | | | 1.22 | | |
| canada | bin-decode | 2.19 | 1.52 | | | 1.44 | | |
| citm_catalog | json-decode | 14.38 | 27.50 | 14.63 | 17.61 | 0.52 | 0.98 | 0.82 |
| citm_catalog | json-encode | 12.56 | 6.18 | 6.65 | 6.15 | 2.03 | 1.89 | 2.04 |
| citm_catalog | bin-encode | 0.66 | 0.36 | | | 1.83 | | |
| citm_catalog | bin-decode | 2.11 | 1.42 | | | 1.49 | | |
| twitter | json-decode | 7.30 | 11.08 | 6.48 | 8.28 | 0.66 | 1.13 | 0.88 |
| twitter | json-encode | 6.92 | 5.16 | 4.96 | 3.06 | 1.34 | 1.40 | 2.26 |
| twitter | bin-encode | 0.69 | 0.66 | | | 1.05 | | |
| twitter | bin-decode | 2.35 | 3.24 | | | 0.73 | | |

Baseline (`weir build -O`; Rust with an empty `RUSTFLAGS`; simd-json detects the CPU when it runs, so its rows here are vector rows):

| input | op | weir | serde | simd-json | sonic-rs | weir/serde | weir/simd-json | weir/sonic-rs |
|---|---|---|---|---|---|---|---|---|
| canada | json-decode | 53.23 | 57.84 | 54.07 | 72.86 | 0.92 | 0.98 | 0.73 |
| canada | json-encode | 80.23 | 25.26 | 48.74 | 27.21 | 3.18 | 1.65 | 2.95 |
| canada | bin-encode | 1.69 | 1.07 | | | 1.58 | | |
| canada | bin-decode | 2.19 | 1.52 | | | 1.44 | | |
| citm_catalog | json-decode | 18.74 | 28.85 | 15.71 | 27.52 | 0.65 | 1.19 | 0.68 |
| citm_catalog | json-encode | 12.60 | 6.19 | 6.91 | 6.53 | 2.04 | 1.82 | 1.93 |
| citm_catalog | bin-encode | 0.68 | 0.36 | | | 1.89 | | |
| citm_catalog | bin-decode | 2.20 | 1.42 | | | 1.55 | | |
| twitter | json-decode | 11.54 | 11.42 | 6.99 | 11.74 | 1.01 | 1.65 | 0.98 |
| twitter | json-encode | 7.25 | 5.17 | 5.37 | 3.40 | 1.40 | 1.35 | 2.13 |
| twitter | bin-encode | 0.71 | 0.66 | | | 1.08 | | |
| twitter | bin-decode | 4.67 | 3.25 | | | 1.44 | | |

Against where the round started (the 9bbfa8323 section below), `json-decode`: at the host CPU canada 69.20 → 48.04, citm 20.56 → 14.38, twitter 12.20 → 7.30; at the baseline 72.40 → 53.23, 20.75 → 18.74, 12.32 → 11.54. systems.md §18.8's targets are met at the host CPU: below serde_json on all three, and 0.98× and 1.13× the faster of simd-json and sonic-rs on citm and twitter. twitter's `bin-decode` at the host CPU is below bincode (5.76 → 2.35 M: one copy per string, 7435, and the vector validator, 7456).

What moved each row is in the decisions named: the vector UTF-8 validator (7456: twitter 11.29 → 9.08 at the host CPU on the old reader), the reader's cursor (7505–7507: twitter 10.09 → 7.64, citm 16.38 → 14.86), one pass per number (7513: canada 77.60 → 48.97), stage 1 by compares (7500: the baseline's stage 1 13.21 / 28.66 / 38.42 → 5.95 / 9.42 / 11.96 for twitter / citm / canada), and text appended from the validated view (7521: twitter at the baseline 13.99 → 11.54).

What is left, by row. The encoders still measure, then write, and are 1.3–3.2× serde_json (research/serde.md §2.3; `plain_end` on 64-byte blocks took 3% off twitter's, 7471). twitter at the baseline: the UTF-8 check without `pshufb` is 2.98 M of 11.54 (7521). twitter at the host CPU against simd-json (1.13×): stage 1 at about 190 instructions a block (1.9 M) and the reader's `fallible` clauses, each a call (7504, 7509). citm against simd-json: `index_block` 31.6% and `j_uint` 18.4% of the decode (7509, 7513).

## 2026-11-16, r7400 Json at 93fe2f4a8 (`JsonIndex` and the reader over it, `plain_end` on `std::scan`): baseline and host CPU, instructions only

    WEIR=/var/tmp/r7400/Json/bench/weir OUT=/var/tmp/r7400/Json/out taskset -c 8-11,24-27 bash bench/serde/run.sh
    WEIR=… OUT=… CPU=native taskset -c 8-11,24-27 bash bench/serde/run.sh

The Weir binary is this commit's (std embedded); `json-decode` is now `from_json_in` with one `JsonIndex` reused for every round (README). Host AMD Ryzen 9 5950X (Zen 3: AVX2, `pclmulqdq`, no AVX-512), one-minute load 41.3 at the baseline run's start and 29.5 at the native one's, above `LOAD_MAX` 4: no wall time, no cycles. `rustc 1.101.0-nightly (3e92e1a2d 2026-11-01)`, clang 23.1.4; crates as in the section below. Both runs exited 0: every (input, op) pair printed the Rust twin's outcome, twitter's `to_json` (477706 bytes) and `to_bytes` (257705) are byte-identical to serde_json's and bincode's, and simd-json's and sonic-rs's encodes differ from serde_json's exactly where the section below says.

Baseline (`weir build -O`; Rust with an empty `RUSTFLAGS`):

| input | op | MB/doc | N | weir | serde | simd-json | sonic-rs | weir/serde | weir/simd-json | weir/sonic-rs |
|---|---|---|---|---|---|---|---|---|---|---|
| canada | json-decode | 2.251 | 50 | 111.59 | 57.84 | 54.07 | 72.86 | 1.93 | 2.06 | 1.53 |
| canada | json-encode | 1.204 | 50 | 80.24 | 25.26 | 48.74 | 27.21 | 3.18 | 1.65 | 2.95 |
| canada | bin-encode | 0.448 | 200 | 1.69 | 1.07 | | | 1.58 | | |
| canada | bin-decode | 0.448 | 200 | 2.19 | 1.52 | | | 1.44 | | |
| citm_catalog | json-decode | 1.727 | 50 | 51.25 | 28.85 | 15.71 | 27.52 | 1.78 | 3.26 | 1.86 |
| citm_catalog | json-encode | 0.500 | 50 | 12.60 | 6.19 | 6.91 | 6.53 | 2.04 | 1.82 | 1.93 |
| citm_catalog | bin-encode | 0.100 | 200 | 0.68 | 0.36 | | | 1.89 | | |
| citm_catalog | bin-decode | 0.100 | 200 | 2.25 | 1.42 | | | 1.58 | | |
| twitter | json-decode | 0.632 | 50 | 26.24 | 11.41 | 6.99 | 11.74 | 2.30 | 3.75 | 2.24 |
| twitter | json-encode | 0.478 | 50 | 7.25 | 5.17 | 5.37 | 3.40 | 1.40 | 1.35 | 2.13 |
| twitter | bin-encode | 0.258 | 200 | 0.71 | 0.66 | | | 1.08 | | |
| twitter | bin-decode | 0.258 | 200 | 4.64 | 3.25 | | | 1.43 | | |

Host CPU (`weir build -O --target-cpu native`; Rust with `RUSTFLAGS=-C target-cpu=native`):

| input | op | MB/doc | N | weir | serde | simd-json | sonic-rs | weir/serde | weir/simd-json | weir/sonic-rs |
|---|---|---|---|---|---|---|---|---|---|---|
| canada | json-decode | 2.251 | 50 | 77.60 | 57.95 | 49.99 | 71.42 | 1.34 | 1.55 | 1.09 |
| canada | json-encode | 1.204 | 50 | 78.40 | 24.37 | 46.48 | 26.32 | 3.22 | 1.69 | 2.98 |
| canada | bin-encode | 0.448 | 200 | 1.32 | 1.07 | | | 1.23 | | |
| canada | bin-decode | 0.448 | 200 | 2.19 | 1.52 | | | 1.44 | | |
| citm_catalog | json-decode | 1.727 | 50 | 28.16 | 27.50 | 14.63 | 17.61 | 1.02 | 1.92 | 1.60 |
| citm_catalog | json-encode | 0.500 | 50 | 12.57 | 6.18 | 6.65 | 6.15 | 2.03 | 1.89 | 2.04 |
| citm_catalog | bin-encode | 0.100 | 200 | 0.66 | 0.36 | | | 1.83 | | |
| citm_catalog | bin-decode | 0.100 | 200 | 2.24 | 1.42 | | | 1.58 | | |
| twitter | json-decode | 0.632 | 50 | 17.60 | 11.08 | 6.48 | 8.28 | 1.59 | 2.72 | 2.13 |
| twitter | json-encode | 0.478 | 50 | 6.92 | 5.16 | 4.96 | 3.06 | 1.34 | 1.40 | 2.26 |
| twitter | bin-encode | 0.258 | 200 | 0.69 | 0.66 | | | 1.05 | | |
| twitter | bin-decode | 0.258 | 200 | 4.65 | 3.24 | | | 1.44 | | |

Every `json-decode` target of systems.md §18.8 is missed, and the reader is slower than the base's (section below: canada 72.40/69.20, citm 20.75/20.56, twitter 12.32/12.20 at the baseline/host CPU). Two costs make the miss, both measured:

- *The whole-text UTF-8 check is scalar.* `JsonIndex::build` calls `std::string::utf8_prefix` once from the first byte past ASCII (byte 47 of citm, 273 of twitter) to the end; at this commit that validator is the byte loop stream Utf8 replaces with a vector one. A build of this commit with that one call removed (a probe tree, not committed) decodes citm in 16.07 M at the host CPU (39.15 M at the baseline) and twitter in 12.13 M (20.78 M): the call is 12.1 M of citm's 28.16 and 5.5 M of twitter's 17.60. canada is ASCII and does not call it.
- *At the baseline, stage 1's classifier has no `pshufb`.* `Block::classify`'s `lookup16` is sixteen byte loads per sixteen lanes without SSSE3, so `index_block` is 55% of citm's baseline decode and 41% of twitter's (about 1 100 instructions a 64-byte block, against about 160 at the host CPU); eight compares instead measured worse at both CPUs (decision 7466). systems.md §18.4 (CPU features as capabilities) is what would let one binary pick.

So at the host CPU, with a vector validator in place of the byte loop (Keiser–Lemire runs well under one instruction a byte), citm would be about 17 M (under serde_json's 27.50 and within 1.5× of simd-json's 14.63) and twitter about 12.5 M (over serde_json's 11.08 and over 1.5× simd-json's 6.48). canada is float parsing (§18.8: reported, not gated).

`perf report --no-children` top symbols, share of user instructions (`weir build -O -g`, 20 rounds; `from_json_in` is inlined into the harness's `decode`, so `decode` is `utf8_prefix` and `JsonIndex::build`'s loop):

| row | top symbols |
|---|---|
| twitter, host CPU (17.60) | `decode` 34.2%, `index_block` 10.2%, `String::from_utf8` 8.5%, `str_tok` 7.0%, `read_field` 6.6%, `Bool` decode 4.6%, `Status` decode 3.2%, `malloc` 2.5% |
| citm, host CPU (28.16) | `decode` 51.6%, `index_block` 16.7%, `j_uint` 8.7%, `read_struct` 5.2%, `free` 3.0%, `read_field` 3.0% |
| canada, host CPU (77.60) | `f32` decode 35.7%, `num_end` 21.9%, `lemire` 14.7%, `(f32, f32)` decode 12.4%, `index_block` 9.0%, `next_element` 4.1% |
| twitter, baseline (26.24) | `index_block` 40.5%, `decode` 21.8%, `read_field` 6.3%, `str_tok` 5.5%, `String::from_utf8` 5.1%, `push_zeros` 3.2% |
| citm, baseline (51.25) | `index_block` 54.9%, `decode` 24.7%, `read_field` 6.2%, `j_uint` 3.3%, `j_struct_end` 2.5% |

What each miss is made of, one sentence each. twitter at the host CPU: the UTF-8 byte loop (5.5 M), then stage 1 (1.8 M for 55 263 tokens in 9 867 blocks) and the second UTF-8 check every decoded `String` still makes (`String::from_utf8`, 1.5 M), which the index's whole-text check makes redundant but the `Decoder` protocol cannot yet say. citm at the host CPU: the UTF-8 byte loop (12.1 M of 28.2) and stage 1 (4.7 M, 27 000 blocks of mostly whitespace). canada at the host CPU: float parsing (`f32` decode, `num_end`, `lemire`: 72% of it) plus stage 1's 7 M over 35 000 blocks; no UTF-8 cost. The baseline rows: the scalar `lookup16` in `index_block`, then the UTF-8 loop. The encoders: `plain_end` now reads 64-byte blocks (decisions 7470–7473): twitter 7.43 → 7.25 at the baseline and 7.15 → 6.92 at the host CPU, citm 12.28 → 12.60 and 12.17 → 12.57 (its strings are short and pay the block setup), canada unchanged.

## 2026-11-15, r7400 base at 9bbfa8323 (before `std::scan`): simd-json and sonic-rs, baseline and host CPU, instructions only

    WEIR=/home/fbernier/code/weir-SimdCodec/target/release/weir OUT=/var/tmp/r7400/Bench/out bash bench/serde/run.sh
    WEIR=… OUT=… CPU=native bash bench/serde/run.sh

The Weir binary is the r7400 integration branch's at 9bbfa8323 (std embedded, not rebuilt); the harness is this branch's. Host AMD Ryzen 9 5950X (Zen 3: AVX2, `pclmulqdq`, no AVX-512), shared with another round: one-minute load 6.9 at the baseline run's start and 8.6 at the native run's, above `LOAD_MAX` 4, so no wall time and no cycles. `rustc 1.101.0-nightly (3e92e1a2d 2026-11-01)`, `clang version 23.1.4`; crates serde 1.0.229, serde_json 1.0.154, simd-json 0.19.0 (default features, `runtime-detection` among them), sonic-rs 0.5.11, bincode 1.3.3, pinned in `rust/Cargo.lock`. Both runs were under `taskset -c 4-7,20-23`.

Every (input, op) pair printed the Rust twin's outcome, and simd-json's and sonic-rs's decodes printed serde_json's on all three documents (same values, same `f32` rounding in canada). twitter's `to_json` (477706 bytes) and `to_bytes` (257705) stayed byte-identical to serde_json's and bincode's. sonic-rs's `to_vec` is byte-identical to serde_json's on all three documents; simd-json's on citm_catalog only: it writes an `f32` widened to `f64` (`-65.61361694335938` where serde_json writes `-65.61362`), so its canada output is 2162405 bytes against 1203993 and its twitter output (`completed_in`, one `f32`) 477720 against 477706, and its canada encode row measures more work than the others'.

Baseline (`weir build -O`; Rust with an empty `RUSTFLAGS`, x86-64 SSE2). `serde` is serde_json for the JSON ops and bincode for the binary ones; simd-json's decode rows include the copy of the document into its reused buffer that `&mut [u8]` needs.

| input | op | MB/doc | N | weir | serde | simd-json | sonic-rs | weir/serde | weir/simd-json | weir/sonic-rs |
|---|---|---|---|---|---|---|---|---|---|---|
| canada | json-decode | 2.251 | 50 | 72.40 | 57.84 | 54.07 | 72.86 | 1.25 | 1.34 | 0.99 |
| canada | json-encode | 1.204 | 50 | 80.32 | 25.26 | 48.74 | 27.21 | 3.18 | 1.65 | 2.95 |
| canada | bin-encode | 0.448 | 200 | 1.72 | 1.07 | | | 1.61 | | |
| canada | bin-decode | 0.448 | 200 | 2.19 | 1.52 | | | 1.44 | | |
| citm_catalog | json-decode | 1.727 | 50 | 20.75 | 28.85 | 15.71 | 27.52 | 0.72 | 1.32 | 0.75 |
| citm_catalog | json-encode | 0.500 | 50 | 12.31 | 6.19 | 6.91 | 6.53 | 1.99 | 1.78 | 1.89 |
| citm_catalog | bin-encode | 0.100 | 200 | 0.68 | 0.36 | | | 1.89 | | |
| citm_catalog | bin-decode | 0.100 | 200 | 2.39 | 1.42 | | | 1.68 | | |
| twitter | json-decode | 0.632 | 50 | 12.32 | 11.42 | 6.99 | 11.74 | 1.08 | 1.76 | 1.05 |
| twitter | json-encode | 0.478 | 50 | 7.46 | 5.17 | 5.37 | 3.40 | 1.44 | 1.39 | 2.19 |
| twitter | bin-encode | 0.258 | 200 | 0.73 | 0.66 | | | 1.11 | | |
| twitter | bin-decode | 0.258 | 200 | 5.77 | 3.25 | | | 1.78 | | |

Host CPU (`weir build -O --target-cpu native`; Rust with `RUSTFLAGS=-C target-cpu=native`):

| input | op | MB/doc | N | weir | serde | simd-json | sonic-rs | weir/serde | weir/simd-json | weir/sonic-rs |
|---|---|---|---|---|---|---|---|---|---|---|
| canada | json-decode | 2.251 | 50 | 69.20 | 57.95 | 49.99 | 71.42 | 1.19 | 1.38 | 0.97 |
| canada | json-encode | 1.204 | 50 | 78.42 | 24.37 | 46.48 | 26.32 | 3.22 | 1.69 | 2.98 |
| canada | bin-encode | 0.448 | 200 | 1.32 | 1.07 | | | 1.23 | | |
| canada | bin-decode | 0.448 | 200 | 2.19 | 1.52 | | | 1.44 | | |
| citm_catalog | json-decode | 1.727 | 50 | 20.56 | 27.50 | 14.63 | 17.61 | 0.75 | 1.41 | 1.17 |
| citm_catalog | json-encode | 0.500 | 50 | 12.18 | 6.18 | 6.65 | 6.15 | 1.97 | 1.83 | 1.98 |
| citm_catalog | bin-encode | 0.100 | 200 | 0.66 | 0.36 | | | 1.83 | | |
| citm_catalog | bin-decode | 0.100 | 200 | 2.37 | 1.42 | | | 1.67 | | |
| twitter | json-decode | 0.632 | 50 | 12.20 | 11.08 | 6.48 | 8.28 | 1.10 | 1.88 | 1.47 |
| twitter | json-encode | 0.478 | 50 | 7.16 | 5.16 | 4.96 | 3.06 | 1.39 | 1.44 | 2.34 |
| twitter | bin-encode | 0.258 | 200 | 0.69 | 0.66 | | | 1.05 | | |
| twitter | bin-decode | 0.258 | 200 | 5.76 | 3.24 | | | 1.78 | | |

Weir binaries, stripped: canada 163056, citm_catalog 310440, twitter 351472 bytes at the baseline (175344, 314536, 347376 at the host CPU), against Rust's 767024, 984112, 1356848 (734240, 943136, 1299488) now that the twin links four libraries.

Reading the decode rows. The base's reader has no vector code, and `--target-cpu native` buys it 1–4% (canada 72.40 → 69.20, citm 20.75 → 20.56, twitter 12.32 → 12.20). At the baseline it is level with sonic-rs, whose structural kernels are then its scalar fallback (0.99, 0.75, 1.05 on canada, citm, twitter), behind serde_json on canada (1.25) and twitter (1.08) and ahead on citm (0.72), and behind simd-json everywhere (1.34, 1.32, 1.76): simd-json picks AVX2 at run time, so its baseline rows already run its vector stage 1 (`perf report` of the baseline twitter binary's `json-decode-simdjson`: `find_structural_bits_avx2` 26.5%, `avx2::deser::parse_str` 5.8%). At the host CPU sonic-rs switches to its AVX2/`pclmulqdq` kernels and drops 29–36% on twitter and citm (11.74 → 8.28, 27.52 → 17.61), simd-json 7–8% (the code around its kernels), serde_json 0–5%. Against §18.8's targets (instructions, both sides at the host CPU): at or below serde_json is met on citm (0.75) and missed on twitter (1.10, needs ≤ 11.08 M from 12.20) and canada (1.19, reported, not gated); within 1.5× of the faster SIMD library, simd-json on both documents, is met on citm already (1.41, bound 21.95 M) and missed on twitter (1.88, needs ≤ 9.72 M, a 20% cut). Instructions undercount what the vector libraries gain in time (one AVX2 instruction classifies 32 bytes); the target is stated in instructions, and wall time awaits a quiet host. The encode rows (§18.8 leaves them out) stand where 9ed68676 left them; the canada encode against simd-json (1.69) is no like-for-like ratio, since simd-json writes 80% more bytes.

### Where the base's `json-decode` instructions go (CPU=native)

    weir build -O -g --target-cpu native -o /var/tmp/r7400/Bench/prof/<input> <input>.weir
    perf record -e instructions:u -o <input>.data /var/tmp/r7400/Bench/prof/<input> json-decode 200 data/<input>.json
    perf report -i <input>.data --no-children --stdio

Top 15 symbols, share of user instructions (200 rounds, so the file read and the last value's bincode are under 1%):

| twitter | % | citm_catalog | % |
|---|---|---|---|
| `JsonReader<Twitter>::read_field` | 25.51 | `JsonReader<CitmCatalog>::read_field` | 36.63 |
| `String::from_utf8` | 16.30 | `JsonReader<CitmCatalog>::read_struct` | 12.64 |
| `codec::str_at` | 7.69 | `codec::int_at` | 11.78 |
| `codec::zeroed` | 6.64 | `codec::j_struct_end` | 8.44 |
| `codec::fill` | 5.06 | `JsonReader<CitmCatalog>::next_element` | 5.81 |
| `DeriveDecode<Status>::decode` | 4.65 | `DeriveDecode<Area>::decode` | 3.75 |
| `DeriveDecode<User>::decode` | 4.43 | libc `malloc` | 2.73 |
| `codec::int_at` | 3.30 | `DeriveDecode<SeatCategory>::decode` | 2.09 |
| `codec::skip_value` | 3.09 | libc `free` | 2.03 |
| `Decode<String>::decode` | 1.55 | `DeriveDecode<Performance>::decode` | 1.77 |
| libc `malloc` | 1.43 | `weir_rt_heap_alloc` | 1.44 |
| `prims::read_short` | 1.34 | `String::from_utf8` | 0.98 |
| `harness::decode<Twitter>` | 1.33 | `codec::zeroed` | 0.87 |
| `codec::j_struct_end` | 1.32 | `codec::str_at` | 0.51 |
| `JsonReader<Twitter>::next_element` | 1.10 | `DeriveDecode<Event>::decode` | 0.51 |

On twitter, a string-heavy document, a decoded `String` is most of it: its UTF-8 check (`from_utf8`, 16.3%), the scan for its end (`str_at`, 7.7%) and its buffer's zero fill and copy (`zeroed` and `fill`, 11.7%), with `malloc`/`free` 2.4%; the key match and the whitespace around it (`read_field`) is the other quarter. On citm, short keys and integers, the reader's walk is: `read_field`, `read_struct`, `j_struct_end` and `next_element` 63.5%, `int_at` 11.8%, the allocator 6.2%. The index of §18.8 replaces the whitespace and end-of-value scans inside `read_field`, `read_struct`, `j_struct_end`, `next_element`, `skip_value` and `str_at`; `std::scan::utf8` replaces `from_utf8`'s loop; the zero fill stays until the copy is single-pass (research/serde-zero-copy.md). The split of `read_field`, `read_struct` and `j_struct_end` follows.

### Inside `read_field`, `read_struct` and `j_struct_end` (CPU=native)

    perf record -c 2000003 -e instructions:u -o <input>.fine.data <input> json-decode 4000 data/<input>.json   # the -g builds above
    perf script -F ip,sym,symoff,dso | …   # samples per symbol+offset, then `llvm-addr2line -i -f` for each address's inline chain
    perf record --call-graph dwarf,1024 -c 2000003 …   # twitter: what `read_field`'s calls cost
    gdb -batch -ex 'break codec.weir:1676' -ex 'break codec.weir:1717' -ex 'ignore 1 1000000' -ex 'ignore 2 1000000' -ex 'run json-decode 1 …' -ex 'info breakpoints'

Every sample of a symbol is put in a class by its inline chain (`seek`/`index_object` first, then `ws`, then `same`/`Eq<&[u8]>::eq`, else the rest). The period is kept under the kernel's 19000 samples/s cap (`perf_event_max_sample_rate`): at 5003 and 200003 it throttled to 2–8K samples. Samples × period / rounds gives instructions per document. `same(&part(..), &nb)` is `std::cmp`'s `Eq for &[u8]` inlined: a length test, then an eight-byte `load_le::<u64>` loop and a byte tail. `read_field` calls no `bcmp` or `memcmp`; its only calls are `str_at`, `key_is`, `skip_value` (all from `seek`/`index_object`) and `jfail`.

| `read_field` | citm_catalog | twitter |
|---|---|---|
| samples, instructions per document | 13675, 6.84 M (25575 calls, 267 each) | 5847, 2.92 M (13939 calls, 210 each) |
| (a) the in-order fast path's `ws` (lines 1646, 1650, 1659; `at` inlined) | 65.1%, 4.45 M, 174 per call | 38.8%, 1.14 M, 81 per call |
| (b) the key comparison (`same`/`part`, inlined word loop) | 12.5%, 0.85 M, 33 per key | 16.4%, 0.48 M, about 36 per key compared |
| (c) `seek`/`index_object` on a miss, inlined code | 0.2% (no call: the samples are layout spill) | 8.7%, 0.26 M |
| (c) their calls (`str_at`, `skip_value`, `plain_end`, `key_is`, `num_end`): call-graph run | none | 3.1% of the whole decode, 0.38 M |
| (d) `read_field`'s own frame (the handler, the `Result` match, line 2022) | 12.7% | 19.5% |
| (d) `j_field`'s own code (loads, the `,`, `"` and `:` tests, `c.at`/`c.first` writes; `c.field = name` 0.05%) and its direct `at` | 9.5% | 16.5% |

Misses: citm_catalog has none; gdb hit `seek` 0 times in one decode. Every key comes in declaration order. On twitter, gdb counted 618 `seek` calls per document and 597 `index_object` scans; a simulation of the cursor over the document gives the same numbers. Of those, 594 are absent `Option` fields:

- `StatusEntities.media` 163
- `UserEntities.url` 155
- `Status.possibly_sensitive` 150
- `Status.retweeted_status` 100
- `User.profile_banner_url` 16
- `Media.source_status_id`/`_str` 10

The other 24 are reordered keys, all in `Sizes` (`medium`, `small`, `thumb`, `large` in another order). Only 21 misses use the 32-key table. A nested object's scan overwrites `c.tobj` (`possibly_sensitive` comes after `entities`), so almost every miss rescans the object from `c.at`: one `skip_value` per remaining member. That makes (c) about 1000 instructions per miss and about 0.64 M per document, 5% of twitter's decode. The table's writes (`c.keys`, `c.klen`) are part of `index_object`'s 145 own samples and are not separable at this resolution.

`read_struct` on citm_catalog (4283 samples, 2.14 M per document, 10927 objects, about 196 instructions each):

- `j_open`'s `ws` before the `{`: 69.2%
- the handler frame (line 2016): 14.8%
- `j_struct`'s `outer = c.start *% 2 +% run` (line 1635): 10.5%
- `j_open`'s `{` and depth tests and its writes: 5.6%

`j_struct_end` on citm_catalog (4110 samples, 2.06 M, about 188 per object):

- `ws` before the `}`: 73.6%
- its own code: 25.2% (the frame, the `}` test, restoring `start`/`run`/`depth`/`first` on lines 1790–1793)
- `at`: 1.2%

It never enters its skip loop, since every citm key is a declared field. On twitter both are small: `read_struct` 182 samples, `j_struct_end` 291.

So citm_catalog's cost is whitespace. The document is 71% whitespace bytes (1227563 of 1727204, pretty-printed). `ws`, at about 7 instructions per byte (9.0 M per document; `at`'s bounds test and four compares), is 48.6% of all its decode samples, across `read_field`, `read_struct`, `j_struct_end`, `next_element` and the value readers. On twitter `ws` is 13.3% of the decode, and the per-key comparison (0.48 M) and the misses (0.64 M) cost about as much as the fast path's whitespace (1.14 M).

## 2026-11-15, r7400-strview at c2a39bb6 (`Decoder::copy_str`, decision 7435): decodes, Weir only, instructions only

    weir build -O -o <out>/<input>.<v> <input>.weir          # v: base = 9bbfa8323's weir, new = this branch's
    perf stat -x, -e instructions:u -r 3 <out>/<input>.<v> <op> <N> data/<input>.json   # and at 1

Both sides built and counted back to back under `taskset -c 12-13,28-29`, one-minute load 25–35 on 32 cpus, so no wall time and no cycles; per document as above, `(N rounds − 1 round) / (N − 1)`. Each pair printed the same outcome. The Rust column is unchanged and not rerun.

| input | op | N | base Minstr | new Minstr | new/base |
|---|---|---|---|---|---|
| canada | json-decode | 50 | 72.40 | 72.40 | 1.000 |
| canada | bin-decode | 200 | 2.19 | 2.19 | 1.000 |
| citm_catalog | json-decode | 50 | 20.75 | 20.58 | 0.992 |
| citm_catalog | bin-decode | 200 | 2.39 | 2.25 | 0.941 |
| twitter | json-decode | 50 | 12.32 | 11.39 | 0.925 |
| twitter | bin-decode | 200 | 5.77 | 4.64 | 0.804 |

- A decoded `String` or `ByteBuf` was a length, a zero-filled buffer, a copy into it and a UTF-8 check; now the reader appends the bytes to a buffer of exactly their capacity (`copy_str`, `Buf::try_extend_from_bytes`) and the check runs over the buffer the `String` then owns. JSON strings with an escape and JSON byte strings still take the zero fill and `read_into`.
- twitter `json-decode` −7.5% (0.93 M per document), close to the 5.7% the 2026-11-11 profile gave the zero fill and copy: twitter is string-heavy. Against serde_json's 11.41 M of that section, 1.08× → 1.00×.
- `bin-decode` −19.6% on twitter, −5.9% on citm_catalog, where a string's share is smaller; against bincode (same section) twitter 1.77× → 1.43×, citm_catalog 1.67× → 1.58× [INFERENCE: the Rust counts are that section's, not rerun].
- canada: no change at two decimals; its document is coordinates, with a handful of strings.
- No row regressed.

## 2026-11-11, r5160-json at 9ed68676 (Ryu `put_f32`, 5333's absent-field scan, probes, r5160-int merged): instructions only

    cargo build --release
    bash bench/serde/run.sh
    target/serde/<input> json-write 1 data/<input>.json out/<input>.weir.json   # canada, citm: cmp against run.sh's out/<input>.rust.json

One-minute load 64 at the start (30–64 around the run), so no wall time and no cycles. Every (input, op) pair printed the Rust twin's outcome. Byte identity against serde_json 1.0.154 and bincode 1.3.3: twitter `to_json` (477706 bytes) and `to_bytes` (257705), canada `to_json` (1203993) and citm_catalog `to_json` (500299) all identical. No float in the three documents takes an exponent; where one does, std writes ryu's `1e16` and serde_json 1.0.154 (zmij) `1e+16` (decision 5334).

| input | op | weir Minstr | rust Minstr | weir/rust | at the previous table | target |
|---|---|---|---|---|---|---|
| canada | json-decode | 72.40 | 57.84 | 1.25 | 1.25 | misses 1.2 |
| canada | json-encode | 80.32 | 25.26 | 3.18 | 6.08 | misses 1.2 |
| canada | bin-encode | 1.72 | 1.07 | 1.61 | 1.62 | misses 1.0 |
| canada | bin-decode | 2.19 | 1.52 | 1.44 | 1.44 | misses 1.0 |
| citm_catalog | json-decode | 20.74 | 28.85 | 0.72 | 0.71 | met |
| citm_catalog | json-encode | 12.31 | 6.19 | 1.99 | 1.99 | misses 1.2 |
| citm_catalog | bin-encode | 0.68 | 0.36 | 1.89 | 1.92 | misses 1.0 |
| citm_catalog | bin-decode | 2.37 | 1.42 | 1.67 | 1.67 | misses 1.0 |
| twitter | json-decode | 12.33 | 11.41 | 1.08 | 1.93 | met |
| twitter | json-encode | 7.46 | 5.17 | 1.44 | 1.44 | misses 1.2 |
| twitter | bin-encode | 0.73 | 0.66 | 1.11 | 1.10 | misses 1.0 |
| twitter | bin-decode | 5.75 | 3.25 | 1.77 | 1.77 | misses 1.0 |

Weir binaries, stripped: canada 163016, citm_catalog 298112, twitter 343240 bytes, against Rust's 466680, 538184, 623256.

What changed and what each miss is made of:

- canada `json-encode` 6.08× → 3.18×: `put_f32` through Ryu (decision 5331), 690.3 → 326.6 instructions per call; 111,126 floats written twice (measure, then write) are still about 72 of the 80.32 M.
- twitter `json-decode` 1.93× → 1.08×: an absent `Option` field's first miss scans from the reader's place instead of the object's start (decision 5333; 22.04 → 12.33 M, same harness built against the old and the new std).
- Every encode row, JSON and binary: the measure-then-write double pass, its zero fill and allocation, 44–49% of the row by the single-pass probe below (serde.md §2.3, a checker change).
- Binary decode rows: each `String` is a length, a zero-filled buffer, a copy and a UTF-8 check, where bincode copies once [INFERENCE: from the twitter json-decode profile at 3da0eaec; `perf record` sampled nothing under this pass's load].
- canada `json-decode` 1.25×: float parsing [INFERENCE: not profiled this pass].

## 2026-11-11, r5160-json-wip (56a42eec plus derived decodes and the eight-byte string scan): instructions only

    cargo build --release
    bash /var/tmp/r5160/JsonFinish/icount.sh   # run.sh's counts without its rebuild: perf stat -e instructions:u at N and 1 rounds, (N − 1) apart

One-minute load 74–125 throughout, so no wall time and no cycles. Every (input, op) pair printed the Rust twin's outcome; twitter's `to_json` and `to_bytes` stayed byte-identical to `serde_json::to_vec` (477706 bytes) and `bincode::serialize` (257705 bytes). Floats now go through `parse_f32`/`put_f32` (correctly rounded, written in place), so this replaces the stale float rows below.

| input | op | weir Minstr | rust Minstr | weir/rust | at 3da0eaec |
|---|---|---|---|---|---|
| canada | json-decode | 72.40 | 57.84 | 1.25 | 1.25 |
| canada | json-encode | 153.59 | 25.26 | 6.08 | 6.08 |
| canada | bin-encode | 1.72 | 1.07 | 1.62 | 1.62 |
| canada | bin-decode | 2.19 | 1.52 | 1.44 | 1.44 |
| citm_catalog | json-decode | 20.48 | 28.85 | 0.71 | 0.72 |
| citm_catalog | json-encode | 12.31 | 6.19 | 1.99 | 2.52 |
| citm_catalog | bin-encode | 0.68 | 0.36 | 1.92 | 1.92 |
| citm_catalog | bin-decode | 2.37 | 1.42 | 1.67 | 1.66 |
| twitter | json-decode | 22.04 | 11.42 | 1.93 | 2.58 |
| twitter | json-encode | 7.46 | 5.17 | 1.44 | 2.91 |
| twitter | bin-encode | 0.73 | 0.66 | 1.10 | 1.10 |
| twitter | bin-decode | 5.75 | 3.25 | 1.77 | 1.77 |

What each worst row is (`perf record -e instructions:u`, `perf report --no-children`, at 3da0eaec):

- canada `json-encode` (6.08×): 92% in `Encode for f32`, `put_f32`'s Grisu-then-exact path, about 345 instructions per float per pass. A Ryu `f2s` for `f32` is on branch r5160-json-ryu (not merged).
- twitter `json-encode` (was 2.91×): 70% in `put_json_str`'s byte loop; `plain_end` now tests eight bytes a step, 15.05 → 7.46 M.
- twitter `json-decode` (was 2.58×): 39% `str_at` (the same scan, now eight bytes a step), 14.6% `skip_value` and 13% `read_field`: the first miss in an object scans it whole, and here the misses are absent `Option` fields (`possibly_sensitive` absent from 150 of 173 statuses, `retweeted_status` from 100, `entities.media` from 163, `user.entities.url` from 155); 7% `String::from_utf8`, 5.7% the zero fill and copy of each decoded `String` (`zeroed`, `fill`).
- The measure-then-write double pass: one `Json`/`Binary` pass into a buffer already sized (a probe copy of harness.weir with that op, /var/tmp/r5160/JsonFinish/passprobe/harness.patch) costs canada json 77.71 of 153.59 M, citm json 8.37 of 15.56, twitter json 7.86 of 15.05, citm bin 0.38 of 0.68, twitter bin 0.40 of 0.73: the second pass, the zero fill and the allocation are 44–49% of every encode row. Adding that op to the harness doubled canada `bin-encode` (1.72 → 3.39 M) in the same binary, so the probe numbers are not this table's.

## 2026-11-11, branch r5160-json-bench at 3529dde1 (r5160-json's decoder 224fed79): instructions only

    cargo build --release
    bash bench/serde/run.sh

AMD Ryzen 9 5950X (`powersave` governor), Linux 7.3.3, clang 23.1.4, rustc 1.101.0-nightly (3e92e1a2d 2026-11-01), serde 1.0.229, serde_json 1.0.154 (pinned in rust/Cargo.lock; from 1.0.151 it formats floats through zmij, `1e+16`, where ryu writes `1e16`; no float in these documents takes an exponent), bincode 1.3.3. The host ran other agents' builds and suites throughout: one-minute load 86–101 (32 CPUs), far above rule 32's gate of 4, so `run.sh` measured no wall time and no cycles (MB/s columns absent), and the build times below are not a measurement. Instruction counts do not depend on load.

**Stale for floats:** at 224fed79 the JSON reader parsed floats with a placeholder that was not correctly rounded, and `Json` wrote floats through `String::push_fmt` (an allocation per float). The branch has since merged r5160-json at 70640d00 (correctly rounded `parse_f32`/`parse_f64`, `put_f32`/`put_f64` written in place) and the three programs check there, but `run.sh` was not run again: the canada rows, every `json-encode` row and twitter's `json-decode` are owed a re-measurement at 70640d00.

Byte identity (twitter.json decoded by each side into its struct tree, then re-encoded):

- `to_json` against `serde_json::to_vec`: identical (477706 bytes)
- `to_bytes` against `bincode::serialize`: identical (257705 bytes)

Every (input, op) pair printed the same outcome on both sides, canada included.

| input | op | MB/doc | N | weir Minstr | rust Minstr | weir/rust instr | outcomes agree |
|---|---|---|---|---|---|---|---|
| canada | json-decode | 2.251 | 50 | 75.87 | 57.84 | 1.31 | yes |
| canada | json-encode | 1.204 | 50 | 203.60 | 25.26 | 8.06 | yes |
| canada | bin-encode | 0.448 | 200 | 1.72 | 1.07 | 1.61 | yes |
| canada | bin-decode | 0.448 | 200 | 2.19 | 1.52 | 1.44 | yes |
| citm_catalog | json-decode | 1.727 | 50 | 20.64 | 28.85 | 0.72 | yes |
| citm_catalog | json-encode | 0.500 | 50 | 15.59 | 6.19 | 2.52 | yes |
| citm_catalog | bin-encode | 0.100 | 200 | 0.68 | 0.36 | 1.89 | yes |
| citm_catalog | bin-decode | 0.100 | 200 | 2.37 | 1.42 | 1.67 | yes |
| twitter | json-decode | 0.632 | 50 | 29.60 | 11.42 | 2.59 | yes |
| twitter | json-encode | 0.478 | 50 | 15.05 | 5.17 | 2.91 | yes |
| twitter | bin-encode | 0.258 | 200 | 0.73 | 0.66 | 1.11 | yes |
| twitter | bin-decode | 0.258 | 200 | 5.77 | 3.25 | 1.78 | yes |

| program | weir bytes | rust bytes | weir stripped | rust stripped | weir build s |
|---|---|---|---|---|---|
| canada | 165960 | 634728 | 150728 | 466680 | 6.85 |
| citm_catalog | 298240 | 727176 | 281728 | 538184 | 31.77 |
| twitter | 351880 | 838616 | 335048 | 623256 | 23.26 |

Rust twin (all three binaries, one crate): 29.19 s from scratch with its dependencies, 14.77 s for the crate alone (`cargo build --release --offline`, at load 86–101).

Reading the rows, not yet traced with a profile:

- canada `json-encode` (8.06×) is float output: 55563 `f32` pairs (111126 floats), each formatted into a fresh `String` by `Json::write_f32` (`push_fmt`, Grisu3 with an exact fallback), twice per float since `to_json` measures and then writes. serde_json writes each with a shortest-digits formatter into the output buffer.
- twitter `json-decode` (2.59×) is string-heavy: every `String` is decoded as a length (`read_str`) then a copy (`read_into`) into a zeroed buffer, then UTF-8-validated, where serde_json copies once while scanning [INFERENCE: the two passes over each string and the zeroing account for most of the gap].
- citm `json-decode` is below Rust (0.72×): mostly short keys and small integers, where Weir's `HashMap` inserts against Rust's `BTreeMap` [INFERENCE].
- The encoders measure, then write: `to_json` and `to_bytes` run the encoding twice (a first pass over an empty buffer for the length, as their docs say), against one pass into a growing `Vec` on the Rust side; `bin-encode` at 1.1–1.9× bounds that cost where nothing else differs.
- Weir binaries are 2.0–3.8× smaller than Rust's (stripped 1.9–3.1×).
