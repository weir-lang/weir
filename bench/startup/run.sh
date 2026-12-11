#!/usr/bin/env bash
# What a natively built program pays between `execve` and `exit_group`, beside the empty Rust
# program: page faults and user/kernel instructions (`perf stat -r $RUNS`), malloc-family calls
# (`alloccount.c` as LD_PRELOAD), syscalls (`strace -f -c`), shared libraries (`DT_NEEDED`), and
# wall time (`perf stat -r $WALL_RUNS` per round, `$ROUNDS` rounds interleaving every binary, the
# median of the rounds' means). Prints a markdown table; results.md holds the last run.
# Usage: bench/startup/run.sh <weir> [<weir> ...], from anywhere: each `weir` builds every
# program (`weir build -O`), named in the table by its argument's position (w1, w2, ...).
#   CPUS=list (default 7), RUNS=n (default 200), WALL_RUNS=n (default 2000), ROUNDS=n
#   (default 3), RUSTC=path (default rustc), TMPDIR on disk.
set -euo pipefail

[ $# -ge 1 ] || { echo "usage: $0 <weir> [<weir> ...]" >&2; exit 2; }
HERE=$(dirname "$(realpath "$0")")
ROOT=$(realpath "$HERE/../..")
CPUS=${CPUS:-7}
RUNS=${RUNS:-200}
WALL_RUNS=${WALL_RUNS:-2000}
ROUNDS=${ROUNDS:-3}
RUSTC=${RUSTC:-rustc}
WEIRS=()
for w in "$@"; do WEIRS+=("$(realpath "$w")"); done
OUT=$(mktemp -d "${TMPDIR:?set TMPDIR on disk}/startup.XXXXXX")
trap 'rm -rf "$OUT"' EXIT

cd "$OUT"
echo hello > input.txt
clang -O2 -shared -fPIC "$HERE/alloccount.c" -o alloccount.so
"$RUSTC" -O "$HERE/empty.rs" -o rust-empty
"$RUSTC" -O -C panic=abort "$HERE/empty.rs" -o rust-empty-abort
BINS=(rust-empty rust-empty-abort)
PROGS=("empty:$HERE/empty.w" "empty-surface:$HERE/empty.weir" "hello:$ROOT/examples/hello.weir"
       "readfile:$HERE/readfile.weir" "pool:$HERE/pool.weir")
k=0
for w in "${WEIRS[@]}"; do
    k=$((k + 1))
    for p in "${PROGS[@]}"; do
        taskset -c "$CPUS" "$w" build -O "${p#*:}" -o "w$k-${p%%:*}" >/dev/null
        BINS+=("w$k-${p%%:*}")
    done
done

# `$1`'s counts: page faults, instructions:u, instructions:k, malloc calls, syscalls, libraries.
counts() {
    local stat allocs calls libs
    stat=$(taskset -c "$CPUS" perf stat -x, -r "$RUNS" -e page-faults,instructions:u,instructions:k \
        "./$1" </dev/null 2>&1 >/dev/null | "$ROOT/bench/perf_counted.sh" page-faults instructions:u instructions:k)
    allocs=$(LD_PRELOAD=./alloccount.so "./$1" </dev/null 2>&1 >/dev/null | sed -n 's/^allocs: //p')
    calls=$(strace -f -c -o "$1.strace" "./$1" </dev/null >/dev/null 2>&1; awk '/^100.00/ {print $4}' "$1.strace")
    libs=$(readelf -d "$1" | sed -n 's/.*Shared library: \[\(.*\)\]/\1/p' | paste -sd' ')
    set -- $stat
    printf '%s | %s | %s | %s | %s | %s' "$1" "$2" "$3" "$allocs" "$calls" "$libs"
}

declare -A WALL
for _ in $(seq "$ROUNDS"); do
    for b in "${BINS[@]}"; do
        us=$(taskset -c "$CPUS" perf stat -r "$WALL_RUNS" "./$b" </dev/null 2>&1 >/dev/null |
            awk '/seconds time elapsed/ {printf "%.1f", $1 * 1e6}')
        WALL[$b]="${WALL[$b]:-} $us"
    done
done
median() { tr ' ' '\n' | grep . | sort -n | awk '{a[NR] = $1} END {print a[int((NR + 1) / 2)]}'; }

echo "| binary | page faults | instructions:u | instructions:k | malloc calls | syscalls | DT_NEEDED | wall µs |"
echo "|---|---|---|---|---|---|---|---|"
for b in "${BINS[@]}"; do
    echo "| $b | $(counts "$b") | $(echo "${WALL[$b]}" | median) |"
done
