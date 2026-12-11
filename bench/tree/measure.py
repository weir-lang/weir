"""Measures bench/tree's binaries: `measure.py OUT CPU "SIZES" OPS RUNS "DISTS" BIN...`.

Each binary in OUT runs every mode of the workload (rust/src/workload.rs) at each log2 size and key
distribution (0 sequential, 1 uniform) under `perf stat`, pinned to CPU, keeping each counter's
minimum over RUNS runs; every binary must print the same checksum. A class's count per operation is
its mode's count less the mode before it (bulk load less key generation, per key; the others less
bulk load, per operation). Prints one markdown table per counter.
"""
import os, subprocess, sys
out, cpu, sizes, ops, runs = sys.argv[1], sys.argv[2], sys.argv[3].split(), int(sys.argv[4]), int(sys.argv[5])
dists, bins = [int(d) for d in sys.argv[6].split()], sys.argv[7:]
EVENTS = ["instructions:u", "cycles:u", "L1-dcache-load-misses:u", "branch-misses:u"]
COUNTED = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "perf_counted.sh")
MODES = {0: "keys", 1: "load", 2: "get", 3: "insert", 4: "scan100", 5: "zipf mix"}
DISTS = {0: "seq", 1: "uniform"}

def measure(b, lg, dist, mode):
    best, outcome = None, None
    for _ in range(runs):
        p = subprocess.run(["perf", "stat", "-x,", "-e", ",".join(EVENTS), "taskset", "-c", cpu,
                            f"{out}/{b}", str(lg), str(dist), str(mode), str(ops)],
                           capture_output=True, text=True, check=True)
        outcome = next(l for l in p.stdout.splitlines() if l.startswith("outcome:"))
        # Each event summed over its counted lines (a hybrid CPU prints one per PMU).
        r = subprocess.run([COUNTED] + EVENTS, input=p.stderr, capture_output=True, text=True, check=True)
        c = dict(zip(EVENTS, map(float, r.stdout.split())))
        best = c if best is None else {e: min(best[e], c[e]) for e in EVENTS}
    return best, outcome

rows = []
for lg in map(int, sizes):
    for dist in dists:
        counts = {}
        for mode in MODES:
            seen = {}
            for b in bins:
                counts[(b, mode)], seen[b] = measure(b, lg, dist, mode)
            if len(set(seen.values())) != 1:
                sys.exit(f"checksums differ at 2^{lg} {DISTS[dist]} {MODES[mode]}: {seen}")
        for mode in range(1, 6):
            base, per = (0, 1 << lg) if mode == 1 else (1, ops)
            cells = {b: {e: (counts[(b, mode)][e] - counts[(b, base)][e]) / per for e in EVENTS}
                     for b in bins}
            rows.append((f"2^{lg}", DISTS[dist], MODES[mode], cells))

names = {"instructions:u": "instructions per operation",
         "L1-dcache-load-misses:u": "L1d load misses per operation",
         "branch-misses:u": "branch misses per operation",
         "cycles:u": "cycles per operation (loaded host: not a measurement, rule 32)"}
for e in ["instructions:u", "L1-dcache-load-misses:u", "branch-misses:u", "cycles:u"]:
    print(f"\n### {names[e]}\n")
    print("| keys | dist | op | " + " | ".join(bins) + " |")
    print("|---|---|---|" + "---:|" * len(bins))
    for n, d, m, cells in rows:
        print(f"| {n} | {d} | {m} | " + " | ".join("%.1f" % cells[b][e] for b in bins) + " |")
