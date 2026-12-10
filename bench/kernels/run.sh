#!/usr/bin/env bash
# Builds the six kernels with `weir build -O` and as hand-written Rust, checks that each pair
# prints the same outcome, and measures them: hyperfine wall time and `perf stat` instructions
# and cycles. Prints a markdown table. Run from the repository root after `cargo build --release`.
#   WEIR=path/to/weir (default target/release/weir), OUT=dir for binaries (default target/kernels)
set -euo pipefail

WEIR=${WEIR:-target/release/weir}
OUT=${OUT:-target/kernels}
KERNELS=(arena_parse ring_audio hash_insert hash_map text_fmt byte_hist)
mkdir -p "$OUT"

# A config file's `[profile.release]` (this repository's, a user-wide one) overrides the manifest's,
# and the environment overrides both: restate the keys those files set, as the manifest has them.
(cd bench/kernels/rust && RUSTC_WRAPPER='' CARGO_PROFILE_RELEASE_LTO=false \
    CARGO_PROFILE_RELEASE_INCREMENTAL=false cargo build --release -q)
# `--report` prints the outcome line the Rust twin prints (decision 4210); a binary reads its
# runtime flags from `WEIR_RT` (decision 4503), which the Rust twin ignores.
export WEIR_RT=--report
for k in "${KERNELS[@]}"; do
    "$WEIR" build -O -o "$OUT/$k" "bench/kernels/$k/$k.weir"
    w=$("$OUT/$k" | head -n 1)
    r=$("bench/kernels/rust/target/release/$k" | head -n 1)
    if [ "$w" != "$r" ]; then
        echo "$k: weir printed '$w', rust printed '$r'" >&2
        exit 1
    fi
done

# Medians over 15 runs after 3 warmups: wall ms, user-space instructions and cycles in millions.
measure() {
    local j
    j=$(mktemp)
    hyperfine -N --style none --warmup 3 --runs 15 --export-json "$j" "$1" >/dev/null 2>&1
    python3 - "$j" <<'EOF'
import json, sys
s = json.load(open(sys.argv[1]))["results"][0]["summary"]
print("%.1f %.0f %.0f" % (s["time_wall_clock"]["median"] * 1000,
                          s["instructions"]["median"] / 1e6, s["cpu_cycles"]["median"] / 1e6))
EOF
    rm -f "$j"
}

echo "| kernel | weir ms | rust ms | weir/rust | weir Minstr | rust Minstr | weir Mcyc | rust Mcyc |"
echo "|---|---|---|---|---|---|---|---|"
for k in "${KERNELS[@]}"; do
    read -r wt wi wc <<<"$(measure "$OUT/$k")"
    read -r rt ri rc <<<"$(measure "bench/kernels/rust/target/release/$k")"
    ratio=$(python3 -c "print('%.2f' % ($wt / $rt))")
    echo "| $k | $wt | $rt | $ratio | $wi | $ri | $wc | $rc |"
done
