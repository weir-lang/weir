#!/usr/bin/env bash
# Builds bench/tree's B+trees (Weir safe and fast, each at `weir build -O` and with
# `--target-cpu native`; the Rust twin at baseline and native; `BTreeMap`; bbtree's
# `unsync::BBTreeMap` when its git dependency builds), checks them, and measures every operation
# class with `perf stat` (instructions, cycles, L1d load misses, branch misses, user space), the
# minimum of RUNS runs, every binary pinned to CPU (measure.py). Prints markdown tables of counts
# per operation. Run from the repository root after `cargo build --release`.
#   WEIR=path/to/weir (default target/release/weir)  OUT=dir for binaries (default target/tree)
#   CPU=cpu to pin to (default 2)  SIZES="log2 sizes" (default "20 24")  OPS=ops per class
#   (default 1000000)  RUNS=runs per cell (default 3)  BBTREE=0 skips the bbtree column
set -euo pipefail

WEIR=${WEIR:-target/release/weir}
OUT=${OUT:-target/tree}
CPU=${CPU:-2}
SIZES=${SIZES:-"20 24"}
OPS=${OPS:-1000000}
RUNS=${RUNS:-3}
BBTREE=${BBTREE:-1}
OUT=$(mkdir -p "$OUT" && cd "$OUT" && pwd)
T=bench/tree

"$WEIR" build -O -o "$OUT/w-safe" "$T/tree_safe.weir"
"$WEIR" build -O -o "$OUT/w-fast" "$T/fast/tree_fast.weir"
"$WEIR" build -O --target-cpu native -o "$OUT/w-safe-native" "$T/tree_safe.weir"
"$WEIR" build -O --target-cpu native -o "$OUT/w-fast-native" "$T/fast/tree_fast.weir"

# A config file's `[profile.release]` overrides the manifest's and the environment overrides
# both: restate the manifest's keys, as bench/kernels/run.sh does.
cargo_build() { # dir target-dir rustflags
    (cd "$1" && RUSTC_WRAPPER='' CARGO_PROFILE_RELEASE_LTO=false \
        CARGO_PROFILE_RELEASE_INCREMENTAL=false CARGO_TARGET_DIR="$2" RUSTFLAGS="$3" \
        cargo build --release -q)
}
cargo_build "$T/rust" "$OUT/rust" ""
cargo_build "$T/rust" "$OUT/rust-native" "-C target-cpu=native"
cp "$OUT/rust/release/tree" "$OUT/r-twin"
cp "$OUT/rust-native/release/tree" "$OUT/r-twin-native"
cp "$OUT/rust/release/btreemap" "$OUT/r-btreemap"
BINS=(w-safe w-fast w-safe-native w-fast-native r-twin r-twin-native r-btreemap)
if [ "$BBTREE" = 1 ]; then
    if cargo_build "$T/bbtree" "$OUT/bbtree" ""; then
        cp "$OUT/bbtree/release/bbtree" "$OUT/r-bbtree"
        BINS+=(r-bbtree)
    else
        echo "bbtree did not build (it needs the network for its git dependency): column skipped" >&2
    fi
fi

# `WEIR_RT=--report` makes a Weir binary print `outcome: value <checksum>`, which the Rust
# binaries print themselves.
export WEIR_RT=--report

# Correctness: the randomized test against the sorted-pairs model (mode 6), natively, on a tree
# of 2^14 keys whose inserts and removes split leaves and inner nodes; the interpreted run is
# `weir run bench/tree/tree_safe.weir -- 11 0 6 1500` (README.md). The default builds run it twice:
# on the CPU's features (the `Wide` branch where it has AVX2) and under `WEIR_CPU=none`, which
# masks them all, so the `Narrow` fallback runs on this host too; both print one checksum.
for b in w-safe w-fast w-safe-native w-fast-native; do
    taskset -c "$CPU" "$OUT/$b" 14 1 6 300000 >"$OUT/$b.check"
done
for b in w-safe w-fast; do
    WEIR_CPU=none taskset -c "$CPU" "$OUT/$b" 14 1 6 300000 >"$OUT/$b.check-none"
    cmp -s "$OUT/$b.check" "$OUT/$b.check-none" ||
        { echo "$b: under WEIR_CPU=none it printed another checksum" >&2; exit 1; }
done

python3 "$T/measure.py" "$OUT" "$CPU" "$SIZES" "$OPS" "$RUNS" "0 1" "${BINS[@]}"
