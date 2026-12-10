#!/usr/bin/env bash
# `std::task::Pool` against `std::net::Evented` on a CPU-bound fan-out (decision 1440): both
# programs, built with `weir build -O` for each (tasks, steps per task, workers) row, must print
# the same outcome; each is then run `$RUNS` times under `perf stat`, pinned to `$CPUS` with
# taskset. Prints a markdown table: wall-clock and CPU (task-clock) means in ms, each with
# perf's run-to-run spread. Run from the repository root after `cargo build --release`;
# results.md holds the last run.
#   WEIR=path/to/weir (default target/release/weir), OUT=dir (default target/pool-bench),
#   CPUS=list (default 0-3), RUNS=n (default 10), WEIR_DEVICE as for any native binary.
set -euo pipefail

WEIR=${WEIR:-target/release/weir}
OUT=${OUT:-target/pool-bench}
CPUS=${CPUS:-0-3}
RUNS=${RUNS:-10}
mkdir -p "$OUT"

# One row each: TASKS WORK WORKERS. Long tasks measure the workers; short ones, the scheduling.
ROWS=("4096 400000 1" "4096 400000 4" "262144 100 1" "262144 100 4")

# `$1`'s wall-clock and task-clock means, in ms, with perf's spread.
measure() {
    local err
    err=$(mktemp)
    taskset -c "$CPUS" perf stat -r "$RUNS" -e task-clock -o "$err" "$1" >/dev/null
    python3 - "$err" <<'EOF'
import re, sys
text = open(sys.argv[1]).read()
cpu = re.search(r"([\d.,]+) msec task-clock.*?\(\s*\+-\s*([\d.]+)%\s*\)", text)
wall = re.search(r"([\d.,]+) \+- ([\d.,]+) seconds time elapsed", text)
c = float(cpu.group(1).replace(",", ""))
w, ws = (float(x.replace(",", "")) * 1000 for x in wall.groups())
print("%.1f ± %.1f | %.1f ± %s%%" % (w, ws, c, cpu.group(2)))
EOF
    rm -f "$err"
}

echo "| tasks | steps | workers | pool wall ms | pool cpu ms | evented wall ms | evented cpu ms |"
echo "|---|---|---|---|---|---|---|"
for row in "${ROWS[@]}"; do
    read -r tasks work workers <<<"$row"
    for p in pool evented; do
        sed -e "s/^const TASKS: Int = .*/const TASKS: Int = $tasks;/" \
            -e "s/^const WORK: Int = .*/const WORK: Int = $work;/" \
            -e "s/^const WORKERS: usize = .*/const WORKERS: usize = $workers;/" \
            "bench/pool/$p.weir" >"$OUT/$p.weir"
        "$WEIR" build -O -o "$OUT/$p" "$OUT/$p.weir"
    done
    a=$("$OUT/pool" | head -n 1)
    b=$("$OUT/evented" | head -n 1)
    if [ "$a" != "$b" ]; then
        echo "pool printed '$a', evented printed '$b'" >&2
        exit 1
    fi
    echo "| $tasks | $work | $workers | $(measure "$OUT/pool") | $(measure "$OUT/evented") |"
done
