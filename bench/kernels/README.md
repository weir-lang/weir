# Kernels against hand-written Rust (roadmap M4 exit)

Six kernels, each a Weir surface program and a Rust twin that computes the same value with the same algorithm and data layout:

- `arena_parse/`: one 64 KiB arithmetic expression is generated once; each of 400 rounds parses it into boxed `Node` variants (`new Num(…)`, `new Mul(…)`) in a fresh arena, evaluates the tree and releases the arena. The parser's `Alloc in r { alloc: tail }` bound matches the Rust twin, whose allocation never fails; it is a choice, not a requirement (decision 451). The Rust twin's bump arena follows `rt.c`'s chunk policy.
- `ring_audio/`: an oscillator accumulates 256-sample periods into a 4096-sample `i32` ring, 8M periods, through `&mut Slice<i32>` sub-views; the index loop's facts prove every access, so `render` has no bounds check.
- `hash_insert/`: an open-addressing `u64` set (2²⁰ slots, linear probing), 60 rounds of 700000 LCG keys; probes are checked (`Panic`), as Rust's indexing is.
- `hash_map/`: the standard library's `std::map::HashMap<u64, u64>` (decision 829) against Rust's `std::collections::HashMap` with the same hasher, rapidhash's fast in-memory one at its fixed seed (decision 4331; FNV-1a on both sides before it), 6 rounds of 700000 LCG keys into a fresh map that grows from 16 slots (Weir) or empty (Rust). It measures library code against library code: SwissTable's control bytes against `std::map`'s, both 16 compared with one SSE2 instruction (`Simd<u8, 16>` in Weir, decision 3866), over dense entries in Weir (decision 1800).
- `text_fmt/`: `std::string::String` against Rust's `String`, 20 rounds of clearing one string and appending, for each of 200000 LCG values, `k=`, the value as a signed decimal (`push_fmt` through `Display for i64`, against `write!`) and `, ` (decision 4039).
- `byte_hist/`: a 64 KiB buffer of LCG bytes scanned 2000 times, each pass counting every byte in a 256-slot `u32` histogram and folding it into a checksum. `scan` keeps `Panic` in its row, so its byte index, histogram slot and loop counter are the trapping forms; the loop's facts entail each one's check, so native code computes them unchecked (core.md §1.3), at `-O0` too, where LLVM would not remove them.

Both sides build with LLVM at `-O2`, one codegen unit, baseline x86-64, a panic aborting, no LTO (`rust/Cargo.toml`; `run.sh` restates its `lto` and `incremental` in the environment, since a config file's profile, user-wide or this repository's, overrides a manifest's); each Weir program ends with its `weir run` outcome, which the Rust twin prints too. The Weir kernels name their sizes as `const` items (decision 471), which compile to the literals the Rust twins write; both sides use `%` for the hash.

**One build flag differs between the two sides.** `weir build -O` passes clang `-falign-loops=64` (the program's loops aligned to 64 bytes); the Rust twins are built without it, so rustc keeps LLVM's default of 16.

    cargo build --release
    bench/kernels/run.sh          # WEIR=… to measure another weir binary, OUT=… for its binaries

`run.sh` checks that each pair prints the same outcome, then reports hyperfine medians over 15 runs: wall time, user-space instructions and cycles. `results.md` holds the last run and the explanation of every difference.

**`base64/`, a kernel against library crates** (decisions 7485–7489). `std::base64` against the Rust crates `base64` (scalar) and `base64-simd` (AVX2 on an AVX2 host), each side clearing one reused buffer and appending to it, over xorshift bytes (`base64.weir`; its Rust twin `base64/rust/`, its own project since it has dependencies). It differs from the six above where its question does: both sides are built for the host CPU (`weir build -O --target-cpu native`, `RUSTFLAGS=-C target-cpu=native`), since the vector paths are the subject, and `base64/run.sh` reports instructions per input byte (a source byte to encode, a letter to decode), a run of N rounds less a run of one, for 1 MiB and 64-byte inputs. The numbers and what explains them are in decision 7487.

    bench/kernels/base64/run.sh   # WEIR=…, OUT=… as above
