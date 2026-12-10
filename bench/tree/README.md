# A B+tree `u64 → u64` against Rust (docs/worklist.md item 6, step 1)

The single-threaded ordered map that docs/worklist.md names as the driving program for systems code, in today's Weir, twice, against its Rust twin, `std::collections::BTreeMap` and bbtree's `unsync::BBTreeMap` (https://github.com/XiangpengHao/bbtree). The findings, ranked, are docs/research/tree-spike.md; the last numbers are results.md.

- `tree_safe.weir`: no `unsafe`. Leaves are 1 KiB structs (`len`, 63 keys, 63 values, `next`), inner nodes 512 B (`len`, 31 keys, 32 children), `align(64)`, each kind in one `Buf` of nodes indexed by ids, so nodes come from two pools that grow by doubling. Unused key slots hold `u64::MAX`, so the in-node search counts the keys below the one sought over the whole column, with no branch per key. Inserts keep an explicit path stack (16 levels), split full nodes (a leaf into 31 and 32 keys, an inner node around its 16th key) and grow a new root. `remove` shifts the leaf's keys and leaves underfull nodes: an emptied leaf stays in the chain and `scan` steps over it.
- `fast/tree_fast.weir` (its package, `fast/weir.pkg`, lets that one module use `unsafe`): the same algorithm and capacities over raw pages, two `alloc_raw` blocks of `u64` words grown by `realloc_raw`. A leaf is 128 words (keys 0..63, a `u64::MAX` sentinel at 63, values 64..127, the next leaf at 127), an inner node 64 (keys 0..31, the sentinel at 31, children 32..64); a node's length is the count of its keys below `u64::MAX`, and every count is eight `Simd<u64, 8>` lanes at a time where the CPU has AVX2 and a scalar loop where it does not (below). Moves within a node and between two nodes are `ptr_move`/`ptr_copy`.
- `rust/`: the twin (`src/bin/tree.rs`, the safe tree's layout in two `Vec`s, idiomatic safe Rust, its split path `#[cold]` and `#[inline(never)]`) and `src/bin/btreemap.rs`, both over `src/workload.rs`, a standalone crate with no dependencies, built offline at `-O2`, one codegen unit, no LTO, a panic aborting (bench/kernels' settings).
- `bbtree/`: bbtree's `unsync::BBTreeMap<u64, u64>` (bulk load by `from_sorted_in`) over the same workload; its git dependency is pinned and needs the network, and `run.sh` skips the column when it does not build.

## The dispatch

Each tree's in-node counts are the ops of a program effect, `Search` (`below`, `upto`), and every method that counts declares `with Search`. Two handlers implement it: `Wide`, which holds the `Avx2` token (`handler Wide for Search with Avx2`), and `Narrow`, which holds none. `main` reads its arguments and dispatches once, `if Cpu.avx2() { with HasAvx2 { with Wide { run(…) } } } else { with Narrow { run(…) } }`, and `run` is the whole workload, the randomized test included. In the safe tree both handlers run the same scalar loops (LLVM vectorizes them where AVX2 is allowed, and at the baseline they are `cmp`/`sbb` runs, its fastest form); in the fast tree `Wide` runs the `Simd<u64, 8>` compares and `Narrow` the scalar loops, since at the baseline target (no 64-bit vector compare in SSE2) the `Simd` form costs 1.8× the scalar one (docs/research/tree-spike.md, gap 1).

The test is hoisted to `main` for two reasons (docs/systems.md §18.4, "Nesting and combining", "An instance holds what its capabilities hold"). It costs one query per run instead of one per count. And a function compiled with a feature is never inlined into code compiled without it: a token installed inside `get` would leave a call per count in a baseline loop. Held above the loop, the token is in the Δ_inst of the `Wide` instance every tree function reaches, so natively each of those has an instance compiled with AVX2 into which the counts inline, while `Narrow`'s instances stay at the baseline. A build with `--target-cpu native` on an AVX2 host folds `Cpu.avx2()` to `true`: one source serves both binaries.

Under the interpreter both branches run: `weir run` answers `Cpu.avx2()` from `WEIR_CPU` (every feature when unset; `WEIR_CPU=none` takes `Narrow`), and the outcome is the same either way. Natively, `run.sh` runs the randomized test on the default builds a second time under `WEIR_CPU=none`, which masks the CPU's features, so the fallback is tested on an AVX2 host.

## The workload

Every binary takes `<log2 n> <dist> <mode> <ops>` and prints `outcome: value <checksum>` (a Weir binary under `WEIR_RT=--report`). It generates `n` sorted keys, sequential (`2i`, `dist` 0) or uniformly random gaps (`dist` 1: each key 2 to 2048 above the one before, even), each key's value `key ^ 0x5555`, then by mode:

| mode | does | per operation |
|---|---|---|
| 0 | generates the keys | |
| 1 | and bulk-loads the tree (full leaves) | mode 1 less mode 0, per key |
| 2 | and `ops` gets of loaded keys drawn uniformly (splitmix64) | less mode 1, per get |
| 3 | and `ops` inserts of `key + 1` (absent, odd) for loaded keys drawn uniformly | less mode 1, per insert |
| 4 | and `ops` scans of 100 entries from a loaded key drawn uniformly | less mode 1, per scan |
| 5 | and `ops` of a Zipfian mix: 95% gets, 5% inserts, keys drawn from an approximate Zipf(1) over ranks (a power-of-two bucket uniform in `0..log2 n`, a rank uniform in the bucket) scattered over the key column | less mode 1, per operation |
| 6 | (Weir only) the randomized test: `ops` inserts, removes, gets and scans over keys below `4 << log2 n`, each checked against a model, a sorted `Buf` of pairs, with the tree's count after each | |

## Running

    cargo build --release
    bench/tree/run.sh            # WEIR, OUT, CPU (default 2), SIZES ("20 24"), OPS (1000000), RUNS (3), BBTREE=0

`run.sh` builds both Weir trees with `weir build -O` and `-O --target-cpu native`, the Rust twin at baseline and native, `BTreeMap` and bbtree; runs the randomized test natively (2^14 keys, 300 000 operations) on the four Weir binaries, and once more on the two default builds under `WEIR_CPU=none`, checking that the fallback prints the same checksum; then `measure.py` runs every binary at every size, distribution and mode under `perf stat -e instructions:u,cycles:u,L1-dcache-load-misses:u,branch-misses:u`, pinned with `taskset`, the minimum of RUNS runs, checks that every binary printed the same checksum, and prints a table per counter. The randomized test under the monitors is `weir run bench/tree/tree_safe.weir -- 11 0 6 1500` (and `fast/tree_fast.weir`), with `WEIR_CPU` unset and `WEIR_CPU=none`: 2^11 keys make a tree of height 2 whose inserts split inner nodes; 13 s and 15 s. spikes/r9200-treespike/variants.sh measures the variants behind docs/research/tree-spike.md's top five.

On a busy host only instructions, L1d misses and branch misses are a measurement; cycles are printed and marked so (docs/agent/rules.md rule 32).
