#!/usr/bin/env bash
# Whether over-alignment buys anything measurable for Weir programs on this machine (results.md):
# false sharing in std::lockfree's map, SIMD loads at offsets from a 64-aligned base, std::map's
# tag placement, each beside a C reference. Builds every Weir program with `weir build -O` (AVX2
# rows with `--target-cpu native`) and the C ones with $CC -O2, runs each configuration RUNS times
# interleaved and pinned (`taskset`), and prints results.md's tables as markdown, each between two
# `uptime` lines. Run from the repository root after `cargo build --release`; needs `perf` (with
# perf_event_paranoid low enough for user counters) and taskset.
#   bash bench/align/run.sh [probe|falseshare|lockfree|simd|hashmap|stdlockfree]...  (default: all
#   but stdlockfree, in order)
#   WEIR=path/to/weir (default target/release/weir), OUT=dir (default target/align-bench),
#   CC=compiler (default clang), RUNS=n (default 5), SIMD_CPU=cpu (default 2),
#   QUIET=load (default 0: off; else each round waits, at most ten minutes, for the one-minute
#   load average to fall below it), LF_MODES=digits (default 0123), FS_ITERS=n (default
#   5000000), FS_SPREAD_ITERS=n (default 20000000)
# stdlockfree: stdlockfree.weir over the real std::lockfree, built by each `weir` of
#   STD_WEIRS=name=path,… (default std=$WEIR; a `weir` embeds its std tree, so name one built from
#   each tree), every build at SL_THREADS (default 1,2,8,16; each thread count's placements
#   from one or both CCDs), runs interleaved across builds; e.g. std before and after decision
#   3876's layout:
#   QUIET=4 STD_WEIRS=base=../weir-AlignBase/target/release/weir,align=target/release/weir \
#     bash bench/align/run.sh stdlockfree
set -euo pipefail
exec python3 "$(dirname "$0")/run.py" "$@"
