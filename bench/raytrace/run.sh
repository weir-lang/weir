#!/usr/bin/env bash
# Builds bench/raytrace's Weir program with `weir build -O` and its C++ twin with g++ -O3 and
# clang++ -O2 -fno-math-errno, runs each at the sample counts given (default 4 40 200) in a directory of its own,
# checks that the Weir image is g++'s byte for byte, and prints a markdown table of wall time,
# task clock, cycles and instructions (perf stat, -r REPEAT). Run from anywhere after
# `cargo build --release`.
#   WEIR=path/to/weir (default target/release/weir), OUT=dir for binaries and images (default
#   target/raytrace), REPEAT=runs per row (default 5), CPU=baseline (default) or CPU=native
#   (Weir with `--target-cpu native`, the twin with `-march=native -ffp-contract=off`, so neither
#   contracts multiplies into FMAs and the images stay comparable).
set -euo pipefail

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
DIR=$ROOT/bench/raytrace
WEIR=$(realpath "${WEIR:-$ROOT/target/release/weir}")
CPU=${CPU:-baseline}
OUT=$(realpath -m "${OUT:-$ROOT/target/raytrace}")/$CPU
REPEAT=${REPEAT:-5}
if [ $# -eq 0 ]; then set -- 4 40 200; fi
SPP=("$@")
mkdir -p "$OUT"
export TMPDIR=${TMPDIR:-$OUT}

case $CPU in
baseline)
    WFLAGS=(-O)
    CFLAGS=()
    ;;
native)
    WFLAGS=(-O --target-cpu native)
    CFLAGS=(-march=native -ffp-contract=off)
    ;;
*)
    echo "CPU is baseline or native" >&2
    exit 2
    ;;
esac

"$WEIR" build "${WFLAGS[@]}" "$DIR/raytrace.weir" -o "$OUT/weir"
g++ -O3 -pthread "${CFLAGS[@]}" "$DIR/smallpt.cpp" -o "$OUT/g++"
clang++ -O2 -fno-math-errno -pthread "${CFLAGS[@]}" "$DIR/smallpt.cpp" -o "$OUT/clang++"

echo "| build | spp | wall s | task clock s | cycles (G) | instructions (G) |"
echo "|---|---|---|---|---|---|"
for spp in "${SPP[@]}"; do
    for b in weir g++ clang++; do
        mkdir -p "$OUT/$b-$spp"
        stat=$(cd "$OUT/$b-$spp" && perf stat -r "$REPEAT" -x, -e task-clock,cycles,instructions \
            "$OUT/$b" "$spp" 2>&1 >/dev/null | grep -oE '[0-9.]+,[a-z]*,(task-clock|cycles|instructions)')
        wall=$(cd "$OUT/$b-$spp" && { TIMEFORMAT=%R; time "$OUT/$b" "$spp" >/dev/null 2>&1; } 2>&1)
        field() { echo "$stat" | grep ",$1" | cut -d, -f1; }
        printf '| %s | %s | %s | %.1f | %.1f | %.1f |\n' "$b" "$spp" "$wall" \
            "$(echo "$(field task-clock) / 1000" | bc -l)" \
            "$(echo "$(field cycles) / 1000000000" | bc -l)" \
            "$(echo "$(field instructions) / 1000000000" | bc -l)"
    done
    cmp -s "$OUT/weir-$spp/image.ppm" "$OUT/g++-$spp/image.ppm" ||
        echo "raytrace: at $spp spp the Weir image differs from g++'s" >&2
done
