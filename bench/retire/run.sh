#!/usr/bin/env bash
# Retirement at one size (20000 rounds of 256 nodes, each owning a 64-byte block), two ways:
# `reclaimer.weir`, deferred through the library (`std::retire::Reclaimer`, decision 9075);
# `inline.weir`, no deferral (each node destroyed where it is made). The built-in budget's
# `reclaim.weir` was removed when the programs moved to the library (round r10144); the runs
# below the first in results.md still show it. Builds each with `weir build -O` and checks the C
# model's checksum (a native binary prints its outcome line only under `WEIR_RT=--report`).
# Prints each one's user-space instructions (`perf stat -e instructions:u`, the mean of RUNS
# runs, which the host's load does not move), per retired value and per value over
# `inline.weir`, and its wall time (hyperfine, median of 15 after 3 warmups, which the load
# does move), beside the model's inline mode at the same parameters. Then the measurement
# decision 962 and 2021 left `try_refill` and a reclaimer strand waiting on (roadmap "Next, in
# order" item 4): how long `reclaim` stalls the retiring thread, and what a reclaimer strand
# would take off it and cost (`strand.c`: each mode's run time and the retiring thread's
# per-batch stall, the median of RUNS runs by run time). Every run is pinned to `$CPUS` (two
# CPUs, so the strand has one of its own). Run from the repository root after
# `cargo build --release`; results.md holds the last run.
#   WEIR=path/to/weir (default target/release/weir), OUT=dir (default target/retire-bench),
#   CC=compiler (default cc), CPUS=list (default 2,3), RUNS=n (default 5)
set -euo pipefail

WEIR=${WEIR:-target/release/weir}
OUT=${OUT:-target/retire-bench}
CC=${CC:-cc}
CPUS=${CPUS:-2,3}
RUNS=${RUNS:-5}
mkdir -p "$OUT"

"$CC" -O2 -pthread -o "$OUT/strand" bench/retire/strand.c
want="outcome: value $("$OUT/strand" inline 20000 256 64 0 | sed 's/.*sum //')"
for p in reclaimer inline; do
    "$WEIR" build -O -o "$OUT/$p" "bench/retire/$p.weir"
    got=$(WEIR_RT=--report "$OUT/$p" | head -n 1)
    if [ "$got" != "$want" ]; then
        echo "$p: weir printed '$got', the model '$want'" >&2
        exit 1
    fi
done

wall() {
    local j
    j=$(mktemp)
    taskset -c "$CPUS" hyperfine -N --style none --warmup 3 --runs 15 --export-json "$j" "$1" \
        >/dev/null 2>&1
    python3 -c 'import json,sys; print("%.1f" % (json.load(open(sys.argv[1]))["results"][0]["summary"]["time_wall_clock"]["median"] * 1000))' "$j"
    rm -f "$j"
}

# The mean user-space instructions of RUNS runs of a binary.
instructions() {
    taskset -c "$CPUS" perf stat -x, -e instructions:u -r "$RUNS" "$1" 2>&1 >/dev/null \
        | awk -F, '/instructions/ { print $1 }'
}

N=$((20000 * 256))
base=$(instructions "$OUT/inline")
echo "| program (20000 rounds of 256, 64-byte blocks) | instructions | per value | over \`inline.weir\` per value | wall ms |"
echo "|---|---|---|---|---|"
for p in reclaimer inline; do
    i=$(instructions "$OUT/$p")
    per=$(awk -v i="$i" -v b="$base" -v n="$N" 'BEGIN { printf "%.1f | %.1f", i / n, (i - b) / n }')
    echo "| \`$p.weir\` (weir -O) | $i | $per | $(wall "$OUT/$p") |"
done
echo "| \`strand inline 20000 256 64 0\` (the model) | | | | $(wall "$OUT/strand inline 20000 256 64 0") |"
echo "(load average: $(cut -d' ' -f1-3 /proc/loadavg) on $(nproc --all) CPUs)"
echo

# One row each: ROUNDS BATCH SIZE WORK_NS.
ROWS=("20000 256 64 0" "20000 64 64 20000" "20000 64 4096 20000" "2000 4096 64 1000000")

# The median of RUNS runs of the model, by run time: its run ms, stall p50, p99, max and per value.
model() {
    for _ in $(seq "$RUNS"); do
        taskset -c "$CPUS" "$OUT/strand" "$@"
    done | sed -E 's/.*run ([0-9.]+) ms, stall p50 ([0-9]+) ns, p99 ([0-9]+) ns, max ([0-9]+) ns, ([0-9.]+) ns per value.*/\1 \2 \3 \4 \5/' \
        | sort -n | sed -n "$(((RUNS + 1) / 2))p"
}

echo "| batches | batch | block bytes | work ns | mode | run ms | stall p50 ns | p99 ns | max ns | stall ns per value |"
echo "|---|---|---|---|---|---|---|---|---|---|"
for row in "${ROWS[@]}"; do
    read -r rounds batch size work <<<"$row"
    for mode in inline strand; do
        read -r run p50 p99 max per <<<"$(model "$mode" "$rounds" "$batch" "$size" "$work")"
        echo "| $rounds | $batch | $size | $work | $mode | $run | $p50 | $p99 | $max | $per |"
    done
done
