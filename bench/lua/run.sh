#!/usr/bin/env bash
# Builds bench/lua's interpreter with `weir build -O`, runs each script of workloads/ (or those named)
# with it and with lua5.4, checks that both print the same, and prints a markdown table of user-space
# cycles and instructions (perf stat), the least of REPEAT runs. Run from anywhere.
#   WEIR=path/to/weir (default target/release/weir), OUT=dir for the binary (default target/lua),
#   LUA=reference (default lua5.4), REPEAT=runs of each (default 3)
set -euo pipefail

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
DIR=$ROOT/bench/lua
WEIR=$(realpath "${WEIR:-$ROOT/target/release/weir}")
OUT=$(realpath -m "${OUT:-$ROOT/target/lua}")
LUA=${LUA:-lua5.4}
REPEAT=${REPEAT:-3}
mkdir -p "$OUT"
export TMPDIR=${TMPDIR:-$OUT}
if [ $# -eq 0 ]; then set -- $(cd "$DIR/workloads" && ls | sed 's/\.lua$//'); fi

"$WEIR" build -O "$DIR/main.weir" -o "$OUT/lua"

# The least cycles and the least instructions of the runs of `$@`, in millions.
least() {
    for _ in $(seq "$REPEAT"); do
        perf stat -x, -e cycles:u,instructions:u "$@" 2>&1 >/dev/null | grep -E 'cycles|instructions' | cut -d, -f1 | paste -sd ' '
    done | awk 'NR == 1 || $1 < c { c = $1 } NR == 1 || $2 < i { i = $2 } END { printf "%.0f %.0f", c / 1e6, i / 1e6 }'
}

echo "| script | cycles (M) | lua5.4 | ratio | instructions (M) | lua5.4 | ratio |"
echo "|---|---|---|---|---|---|---|"
for s in "$@"; do
    f=$DIR/workloads/$s.lua
    cmp -s <("$OUT/lua" "$f") <("$LUA" "$f") || echo "run.sh: $s prints something else than $LUA does" >&2
    read -r c i <<<"$(least "$OUT/lua" "$f")"
    read -r rc ri <<<"$(least "$LUA" "$f")"
    awk -v s="$s" -v c="$c" -v rc="$rc" -v i="$i" -v ri="$ri" \
        'BEGIN { printf "| %s | %d | %d | %.2f | %d | %d | %.2f |\n", s, c, rc, c / rc, i, ri, i / ri }'
done
