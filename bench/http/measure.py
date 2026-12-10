#!/usr/bin/env python3
"""Turns the raw files run.sh leaves in its output directory into markdown.

    measure.py report DIR NAME...   the report for the servers NAME... (run.sh's names)
    measure.py machine              the machine header alone

Per server, DIR holds: NAME.rss (idle and loaded RSS, KiB), NAME.<cfg>.r<k>.json (oha, one per
measured run; cfg is ka64, ka255 or nka64; k is 1..REPS), NAME.s0.strace and NAME.s1.strace
(strace -c -f at startup, and after NAME.s1.json, the 10k-request run), NAME.perfstat (perf stat
-x counts for NAME.perf.json's requests), NAME.perf.top (perf report, flat), NAME.load (the
one-minute load average before its throughput runs), NAME.error and NAME.check when a server
failed. Spread is (max - min) / median over the repeated runs, shown when above 5%. Throughput is
reported only for a server whose runs started below LOAD_MAX and never under SMOKE=1: the other
cells say why they were not measured, beside the count of oha runs that parsed.
"""

import glob
import json
import os
import platform
import statistics
import subprocess
import sys

CFGS = [
    ("ka64", "keep-alive, 64 connections"),
    ("ka255", "keep-alive, 255 connections"),
    ("nka64", "no keep-alive, 64 connections"),
]
SPREAD_LIMIT = 5.0  # percent


def read(path):
    try:
        with open(path) as f:
            return f.read()
    except OSError:
        return ""


def oha(path):
    """The oha JSON at path as the fields used here, or None when unusable."""
    try:
        with open(path) as f:
            d = json.load(f)
    except (OSError, ValueError):
        return None
    s = d.get("summary", {})
    pct = d.get("latencyPercentiles", {})
    rps = s.get("requestsPerSec")
    if rps is None:
        return None
    status = d.get("statusCodeDistribution", {})
    return {
        "rps": rps,
        # Latencies are seconds in oha's JSON; the report shows microseconds.
        "p50": pct.get("p50"),
        "p99": pct.get("p99"),
        "p999": pct.get("p99.9"),
        "ok": sum(int(v) for k, v in status.items() if k.startswith("2")),
        "aborted": sum(int(v) for v in d.get("errorDistribution", {}).values()),
    }


def strace(path):
    """{syscall: calls} from `strace -c` output, or None when there is no output."""
    calls = {}
    for line in read(path).splitlines():
        f = line.split()
        # Rows: % time, seconds, usecs/call, calls, [errors], syscall. Rows with calls > 0 have
        # the usecs/call column, so the calls column is the fourth field.
        if len(f) not in (5, 6) or not f[0].replace(".", "", 1).isdigit() or not f[3].isdigit():
            continue
        name = f[-1]
        if name == "total" or not name.replace("_", "").isalnum():
            continue
        calls[name] = int(f[3])
    return calls or None


def machine():
    model = cores = ""
    for line in read("/proc/cpuinfo").splitlines():
        if line.startswith("model name") and not model:
            model = line.split(":", 1)[1].strip()
        if line.startswith("cpu cores") and not cores:
            cores = line.split(":", 1)[1].strip()
    threads = os.cpu_count() or 0
    try:
        oha_v = subprocess.run(["oha", "--version"], capture_output=True, text=True).stdout.strip()
    except OSError:
        oha_v = "oha: not found"
    try:
        perf_v = subprocess.run(["perf", "--version"], capture_output=True, text=True).stdout.strip()
    except OSError:
        perf_v = "perf: not found"
    smt = "on" if cores and threads > int(cores) else "off"
    return [
        f"- CPU: {model}, {cores} cores, {threads} threads (SMT {smt})",
        f"- Kernel: {platform.release()}",
        f"- Servers pinned to CPUs {os.environ.get('SERVER_CPUS', '0-1')}; load (oha, holdconns) to CPUs {os.environ.get('LOAD_CPUS', '4-15')}",
        f"- Load generator: {oha_v}; {perf_v}",
        f"- Runs: {os.environ.get('REPS', '3')} each, median reported; warm-up {os.environ.get('WARM_S', '2')} s, measured {os.environ.get('MEAS_S', '10')} s"
        + (" (SMOKE=1: a check that every server answers and every number parses, not a measurement)" if os.environ.get("SMOKE", "0") == "1" else ""),
    ]


def spread(vals):
    """(max - min) / median in percent, or None with fewer than two values."""
    if len(vals) < 2:
        return None
    m = statistics.median(vals)
    return (max(vals) - min(vals)) / m * 100 if m else None


def cell(vals, fmt):
    """Median of vals in fmt, with the spread when it is above SPREAD_LIMIT."""
    if not vals:
        return "n/a"
    s = fmt(statistics.median(vals))
    sp = spread(vals)
    if sp is not None and sp > SPREAD_LIMIT:
        s += f" (spread {sp:.0f}%)"
    return s


def us(v):
    return f"{v * 1e6:.0f}"


def rps(v):
    return f"{v:.0f}"


def runs_for(out, name, cfg):
    files = sorted(glob.glob(os.path.join(out, f"{name}.{cfg}.r*.json")))
    return [r for r in (oha(f) for f in files) if r]


def refusal(out, name):
    """Why the server's throughput is not reported, or None when it is."""
    if os.environ.get("SMOKE", "0") == "1":
        return "not measured (smoke)"
    load = read(os.path.join(out, f"{name}.load")).strip()
    if not load:
        return "not measured"
    if float(load) >= float(os.environ.get("LOAD_MAX", "4")):
        return f"not measured (load {load})"
    return None


def throughput_table(out, names, cfg):
    lines = [f"**{dict(CFGS)[cfg]}**", "", "| server | req/s | p50 µs | p99 µs | p99.9 µs | aborted at deadline | runs |",
             "|---|---:|---:|---:|---:|---:|---:|"]
    for name in names:
        runs = runs_for(out, name, cfg)
        if not runs:
            lines.append(f"| {name} | n/a | n/a | n/a | n/a | n/a | 0 |")
            continue
        why = refusal(out, name)
        if why:
            lines.append(f"| {name} | {why} | | | | {sum(r['aborted'] for r in runs)} | {len(runs)} |")
            continue
        lines.append(
            f"| {name} | {cell([r['rps'] for r in runs], rps)} | "
            f"{cell([r['p50'] for r in runs if r['p50'] is not None], us)} | "
            f"{cell([r['p99'] for r in runs if r['p99'] is not None], us)} | "
            f"{cell([r['p999'] for r in runs if r['p999'] is not None], us)} | "
            f"{sum(r['aborted'] for r in runs)} | {len(runs)} |"
        )
    return "\n".join(lines)


def rss_table(out, names):
    lines = ["| server | idle KiB | 64 keep-alive KiB | KiB/conn |", "|---|---:|---:|---:|"]
    for name in names:
        vals = read(os.path.join(out, f"{name}.rss")).split()
        if len(vals) != 2:
            lines.append(f"| {name} | n/a | n/a | n/a |")
            continue
        idle, loaded = int(vals[0]), int(vals[1])
        lines.append(f"| {name} | {idle} | {loaded} | {(loaded - idle) / 64:.1f} |")
    return "\n".join(lines)


def syscall_table(out, names):
    lines = ["| server | requests | syscalls/req | top syscalls per request |", "|---|---:|---:|---|"]
    for name in names:
        s0 = strace(os.path.join(out, f"{name}.s0.strace"))
        s1 = strace(os.path.join(out, f"{name}.s1.strace"))
        req = oha(os.path.join(out, f"{name}.s1.json"))
        if not s0 or not s1 or not req or not req["ok"]:
            lines.append(f"| {name} | n/a | n/a | n/a |")
            continue
        n = req["ok"]
        delta = {k: (s1.get(k, 0) - s0.get(k, 0)) / n for k in s1}
        total = sum(delta.values())
        top = sorted(delta.items(), key=lambda kv: -kv[1])[:6]
        top_s = ", ".join(f"{k} {v:.2f}" for k, v in top if v >= 0.005)
        lines.append(f"| {name} | {n} | {total:.2f} | {top_s} |")
    return "\n".join(lines)


def perfstat(path):
    """{event: count} from `perf stat -x,` output."""
    counts = {}
    for line in read(path).splitlines():
        f = line.split(",")
        if len(f) >= 3 and f[0].strip().isdigit():
            counts[f[2].strip()] = int(f[0])
    return counts


def perf_table(out, names):
    lines = ["| server | requests | instructions/req | cycles/req | IPC |", "|---|---:|---:|---:|---:|"]
    for name in names:
        c = perfstat(os.path.join(out, f"{name}.perfstat"))
        req = oha(os.path.join(out, f"{name}.perf.json"))
        if not c or not req or not req["ok"] or "instructions" not in c or "cycles" not in c:
            lines.append(f"| {name} | n/a | n/a | n/a | n/a |")
            continue
        n = req["ok"]
        ins, cyc = c["instructions"], c["cycles"]
        lines.append(f"| {name} | {n} | {ins / n:.0f} | {cyc / n:.0f} | {ins / cyc:.2f} |")
    return "\n".join(lines)


def top_symbols(out, name, count=8):
    rows = [r for r in read(os.path.join(out, f"{name}.perf.top")).splitlines() if r.strip()]
    return rows[:count]


def errors(out, names):
    rows = []
    for name in names:
        path = os.path.join(out, f"{name}.error")
        if os.path.exists(path):
            rows.append(f"- {name}: " + " | ".join(l.strip() for l in read(path).splitlines() if l.strip()))
    return rows


def loads(out, names):
    got = [(n, read(os.path.join(out, f"{n}.load")).strip()) for n in names]
    return [f"- One-minute load before each server's throughput runs (reported below {os.environ.get('LOAD_MAX', '4')}): "
            + ", ".join(f"{n} {l or 'n/a'}" for n, l in got)]


def report(out, names):
    lines = ["## Machine", ""] + machine() + loads(out, names) + [""]
    lines += [f"## Throughput (oha, {os.environ.get('MEAS_S', '10')} s per run, {os.environ.get('WARM_S', '2')} s warm-up)", ""]
    for cfg, _ in CFGS:
        lines += [throughput_table(out, names, cfg), ""]
    lines += ["## Memory: RSS (VmRSS) before and after 64 keep-alive connections", "", rss_table(out, names), ""]
    lines += [f"## Syscalls per keep-alive request (strace -c -f, {os.environ.get('REQ_SYS', '10000')} requests, startup subtracted)", "",
              syscall_table(out, names), ""]
    lines += [f"## Instructions and cycles per request (perf stat -p, {os.environ.get('REQ_PERF', '200000')} keep-alive requests)", "",
              perf_table(out, names), ""]
    lines += [f"## perf record top symbols (flat, {os.environ.get('REQ_PERF', '200000')} keep-alive requests)", ""]
    for name in names:
        rows = top_symbols(out, name)
        if rows:
            lines += [f"**{name}**", "", "```"] + rows + ["```", ""]
    errs = errors(out, names)
    if errs:
        lines += ["## Failures", ""] + errs + [""]
    print("\n".join(lines))


def main(argv):
    if len(argv) >= 2 and argv[1] == "machine":
        print("\n".join(machine()))
        return 0
    if len(argv) >= 4 and argv[1] == "report":
        report(argv[2], argv[3:])
        return 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
