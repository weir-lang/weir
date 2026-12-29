#!/usr/bin/env bash
# What passing a message between tasks costs: ring.weir on `std::task::Pool` against ring.go, built
# with `weir build -O` and `go build`, for each (tasks, workers) row. Each program runs `$RUNS`
# times, by turns, pinned to `$CPUS`. Prints a markdown table: the median of the nanoseconds a hop
# with the least and the most, context switches a hop and CPUs in use. Run from the repository root
# after `cargo build --release`; results.md holds the last run.
#   WEIR=path/to/weir (default target/release/weir), OUT=dir (default target/ring-bench),
#   CPUS=list (default 0-7), RUNS=n (default 7), HOPS=n (default 1000000)
set -euo pipefail

WEIR=${WEIR:-target/release/weir}
OUT=${OUT:-target/ring-bench}
export CPUS=${CPUS:-0-7} RUNS=${RUNS:-7} HOPS=${HOPS:-1000000}
mkdir -p "$OUT"
"$WEIR" build -O -o "$OUT/weir" bench/ring/ring.weir
go build -o "$OUT/go" bench/ring/ring.go

python3 - "$OUT" <<'EOF'
import os, re, statistics, subprocess, sys, time

out, cpus = sys.argv[1], os.environ["CPUS"]
runs, hops = int(os.environ["RUNS"]), int(os.environ["HOPS"])


def run(name, tasks, workers):
    args = [str(tasks), str(workers), str(hops)] if name == "weir" else [str(tasks), str(hops)]
    perf = ["taskset", "-c", cpus, "perf", "stat", "-x,", "-e", "context-switches,task-clock"]
    began = time.monotonic()
    p = subprocess.run(perf + [f"{out}/{name}"] + args, capture_output=True, text=True, check=True,
                       env={**os.environ, "GOMAXPROCS": str(workers)})
    took = time.monotonic() - began
    count = lambda event: float(re.search(r"([\d.]+),\w*," + event, p.stderr)[1])
    return int(p.stdout), count("context-switches") / hops, count("task-clock") / 1e3 / took


print("| tasks | workers | weir ns | switches | CPUs | go ns | switches | CPUs |")
print("|---|---|---|---|---|---|---|---|")
for tasks in (2, 8, 64):
    for workers in (1, 2, 4, 8):
        rows = {"weir": [], "go": []}
        for _ in range(runs):
            for name, row in rows.items():
                row.append(run(name, tasks, workers))
        cells = []
        for row in rows.values():
            ns, switches, used = (sorted(column) for column in zip(*row))
            mid = statistics.median
            cells.append(f"{mid(ns):.0f} ({ns[0]}-{ns[-1]}) | {mid(switches):.3f} | {mid(used):.1f}")
        print(f"| {tasks} | {workers} | {' | '.join(cells)} |", flush=True)
EOF
