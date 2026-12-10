#!/usr/bin/env python3
# The per-function axes of docs/research/check-scaling.md: instructions of `weir check --lib` on
# one function growing along one axis (axes.py), n = 0, 50..800, each run pinned to one cpu of the
# list, and per axis the log-log least-squares exponent of what the axis adds (n = 0 subtracted) and that of the last doubling.
# Usage: axes.sh <weir> <cpu,cpu,...> [axis...]; programs go to $TMPDIR/check-axes.
import math, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from queue import Queue

weir = os.path.realpath(sys.argv[1])
cpus = Queue()
for c in sys.argv[2].split(","):
    cpus.put(c)
here = os.path.dirname(os.path.realpath(__file__))
axes = sys.argv[3:] or ["stmts", "qexits", "q0", "lets", "loans", "blocks", "arms", "generic", "handlers", "calls"]
sizes = [0, 50, 100, 200, 400, 800]
# The parser's nesting limit (1,000 levels) stops `blocks` short of 800.
small = [0, 25, 50, 100, 200, 400]
sizes_of = lambda a: small if a == "blocks" else sizes
d = os.path.join(os.environ["TMPDIR"], "check-axes")
os.makedirs(d, exist_ok=True)


def run(job):
    axis, n = job
    f = os.path.join(d, f"{axis}-{n}.weir")
    with open(f, "w") as out:
        subprocess.run(["python3", os.path.join(here, "axes.py"), axis, str(n)], stdout=out, check=True)
    cpu = cpus.get()
    try:
        r = subprocess.run(["taskset", "-c", cpu, "perf", "stat", "-x,", "-e", "instructions:u", weir, "check", "--lib", f],
                           capture_output=True, text=True)
    finally:
        cpus.put(cpu)
    ins = next(int(l.split(",")[0]) for l in r.stderr.splitlines() if "instructions" in l)
    rc = subprocess.run([weir, "check", "--lib", f], capture_output=True).returncode
    return axis, n, ins, rc


with ThreadPoolExecutor(cpus.qsize()) as ex:
    res = list(ex.map(run, [(a, n) for a in axes for n in sizes_of(a)]))
for a in axes:
    allp = [(n, i, rc) for (x, n, i, rc) in res if x == a]
    zero = allp[0][1]
    # The fit is over what the axis adds: the same program at n = 0 subtracted.
    pts = [(n, i - zero, rc) for n, i, rc in allp[1:]]
    xs = [math.log(n) for n, _, _ in pts]
    ys = [math.log(i) for _, i, _ in pts]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    k = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    last = math.log(pts[-1][1] / pts[-2][1]) / math.log(2)
    cells = " ".join(f"{n}:{i / 1e6:.0f}{'' if rc == 0 else '!'}" for n, i, rc in allp)
    print(f"{a}\t{cells}\tfit {k:.2f}\tlast {last:.2f}", flush=True)
