#!/usr/bin/env bash
# Runs bench/cpu: pair.weir's search (its header; docs/systems.md §18.4) built by a default
# `weir build -O` (x86-64 baseline, its kernel under `Widest`) and by `weir build -O
# --target-cpu native`, on rebar's OpenSubtitles English sample (bench/regex/fetch.sh). Checks
# that every build and level prints the same count, then measures user instructions and cycles
# per haystack byte with perf stat, (R rounds - 1 round) / (R - 1) / bytes, the best of RUNS,
# pinned to one cpu. The default build is measured as the CPU is and with each level forced by
# `WEIR_CPU`. Prints markdown.
# Run from anywhere after `cargo build --release`.
#   WEIR=path/to/weir (default target/release/weir), OUT=dir for binaries (default target/cpu)
#   ROUNDS=3000, RUNS=3, PIN=cpu (default the lowest cpu this script may use)
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
WEIR=$(realpath "${WEIR:-$ROOT/target/release/weir}")
OUT=$(realpath -m "${OUT:-$ROOT/target/cpu}")
ROUNDS=${ROUNDS:-3000}
RUNS=${RUNS:-3}
PIN=${PIN:-$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')}
"$ROOT/bench/regex/fetch.sh"
# The program opens its haystack from the working directory, which a relative path names.
cd "$ROOT/bench/regex/data/haystacks/opensubtitles"
HAY=en-sampled.txt
NEEDLE=("Sherlock Holmes" 7 9)
mkdir -p "$OUT"
"$WEIR" build -O -o "$OUT/pair.base" "$HERE/pair.weir"
"$WEIR" build -O --target-cpu native -o "$OUT/pair.native" "$HERE/pair.weir"
BYTES=$(stat -c %s "$HAY")

# run <bin> <WEIR_CPU or ""> <mode> <rounds>: the count it prints.
run() {
    env ${2:+WEIR_CPU=$2} taskset -c "$PIN" "$1" "$4" "$HAY" "${NEEDLE[@]}" "$3"
}
# counters <bin> <cpu> <mode> <rounds>: user instructions and cycles.
counters() {
    env ${2:+WEIR_CPU=$2} taskset -c "$PIN" perf stat -x, -e instructions:u,cycles:u \
        "$1" "$4" "$HAY" "${NEEDLE[@]}" "$3" 2>&1 >/dev/null |
        awk -F, '$3 ~ /^instructions/ {i=$1} $3 ~ /^cycles/ {c=$1} END {print i, c}'
}
# row <label> <bin> <cpu> <mode>: the markdown row, the best of RUNS.
row() {
    local best_i="" best_c="" ia ca ib cb
    for _ in $(seq "$RUNS"); do
        read -r ia ca <<<"$(counters "$2" "$3" "$4" "$ROUNDS")"
        read -r ib cb <<<"$(counters "$2" "$3" "$4" 1)"
        best_i=$(python3 -c "print(min(x for x in [($ia-$ib)/($ROUNDS-1)/$BYTES, ${best_i:-1e9}]))")
        best_c=$(python3 -c "print(min(x for x in [($ca-$cb)/($ROUNDS-1)/$BYTES, ${best_c:-1e9}]))")
    done
    printf '| %s | %s | %s | %.4f | %.4f |\n' "$1" "${3:-(detected)}" "$4" "$best_i" "$best_c"
}

want=$(run "$OUT/pair.native" "" once 1)
for mode in once each; do
    for cpu in "" none sse42 sse42,bmi2 avx2; do
        got=$(run "$OUT/pair.base" "$cpu" "$mode" 1)
        [ "$got" = "$want" ] || {
            echo "run.sh: the default build printed '$got' at WEIR_CPU='$cpu' $mode, native '$want'" >&2
            exit 1
        }
    done
done

echo "- host: $(grep -m 1 '^model name' /proc/cpuinfo | sed 's/.*: //'); $(clang --version | head -n 1); haystack $BYTES bytes, $want"
echo
echo "| build | WEIR_CPU | Widest | instructions/byte | cycles/byte |"
echo "|---|---|---|---|---|"
for mode in once each; do
    row "--target-cpu native" "$OUT/pair.native" "" "$mode"
    for cpu in "" avx2 sse42 none; do
        row "default" "$OUT/pair.base" "$cpu" "$mode"
    done
done
