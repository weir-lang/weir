#!/usr/bin/env bash
# std::base64 against the Rust crates `base64` (scalar) and `base64-simd` (AVX2 on an AVX2 host),
# both sides built for this host's CPU: `weir build -O --target-cpu native`, and the Rust twin
# with `RUSTFLAGS=-C target-cpu=native`. Checks that each (lib, op, size) prints Weir's outcome,
# then prints a markdown table of user-space instructions per input byte (a source byte to
# encode, a letter to decode): `perf stat -e instructions:u` of a run of N rounds less a run of
# one, over (N - 1) * size, so the setup cancels. Run from the repository root after
# `cargo build --release`.
#   WEIR=path/to/weir (default target/release/weir), OUT=dir for the binary (default target/kernels)
set -euo pipefail

WEIR=${WEIR:-target/release/weir}
OUT=${OUT:-target/kernels}
mkdir -p "$OUT"

# As bench/kernels/run.sh: the environment restates the manifest's profile over config files'.
(cd bench/kernels/base64/rust && RUSTC_WRAPPER='' CARGO_PROFILE_RELEASE_LTO=false \
    CARGO_PROFILE_RELEASE_INCREMENTAL=false RUSTFLAGS='-C target-cpu=native' \
    cargo build --release -q)
"$WEIR" build -O --target-cpu native -o "$OUT/base64" bench/kernels/base64/base64.weir
RUST=bench/kernels/base64/rust/target/release/base64_bench

# User-space instructions of one run of the command.
instr() {
    perf stat -x, -e instructions:u "$@" 2>&1 >/dev/null | awk -F, '/instructions/ { print $1 }'
}

# Instructions per input byte of `op` over `size` bytes, `n` rounds against one.
per_byte() {
    local size=$1 n=$2 op=$3
    shift 3
    local one many
    one=$(instr "$@" "$op" "$size" 1)
    many=$(instr "$@" "$op" "$size" "$n")
    local bytes=$size
    if [ "$op" = decode ]; then bytes=$(((size + 2) / 3 * 4)); fi
    python3 -c "print('%.3f' % (($many - $one) / (($n - 1) * $bytes)))"
}

for op in encode decode; do
    for size in 1048576 64; do
        w=$("$OUT/base64" "$op" "$size" 3)
        for lib in base64 base64-simd; do
            r=$("$RUST" "$lib" "$op" "$size" 3)
            if [ "$w" != "$r" ]; then
                echo "$op $size: weir printed '$w', $lib printed '$r'" >&2
                exit 1
            fi
        done
    done
done

echo "| op | input | weir | base64 | base64-simd |"
echo "|---|---|---|---|---|"
for op in encode decode; do
    for spec in "1048576 41" "64 400001"; do
        read -r size n <<<"$spec"
        w=$(per_byte "$size" "$n" "$op" "$OUT/base64")
        s=$(per_byte "$size" "$n" "$op" "$RUST" base64)
        v=$(per_byte "$size" "$n" "$op" "$RUST" base64-simd)
        echo "| $op | $size B | $w | $s | $v |"
    done
done
