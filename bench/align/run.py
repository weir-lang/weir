#!/usr/bin/env python3
"""Reproduces every table of bench/align/results.md (see run.sh for the environment).

Sections, run in this order unless named on the command line:
  probe       where std's lock-free map places its header and pin records, and std's map its tags
  falseshare  falseshare.c: the hardware's false-sharing cost (alignas 8/64/128 counters; lines
              that miss, interleaved by 64 or 128 bytes)
  lockfree    lockfree.weir: the map's pin/get/insert/churn under par, per pin and header placement
  stdlockfree stdlockfree.weir: the same four modes over the real std::lockfree, built by each weir
              of STD_WEIRS (std before and after decision 3876's layout), interleaved
  simd        simd.weir and simd.c: Simd<u8, 16|32> loads at offsets 0..48 from a 64-aligned base
  hashmap     hashmap.weir: std::map's insert and lookup with its tag buffer placed per offset
Each configuration runs RUNS times, interleaved round by round (every configuration once per
round), pinned with taskset; tables give the median and, in brackets, the minimum and maximum.
"""
import os
import re
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HERE = os.path.join(ROOT, "bench", "align")
WEIR = os.path.abspath(os.environ.get("WEIR", os.path.join(ROOT, "target", "release", "weir")))
OUT = os.path.abspath(os.environ.get("OUT", os.path.join(ROOT, "target", "align-bench")))
CC = os.environ.get("CC", "clang")
RUNS = int(os.environ.get("RUNS", "5"))
os.makedirs(OUT, exist_ok=True)


def sh(cmd, **kw):
    return subprocess.run(cmd, check=True, capture_output=True, text=True, **kw).stdout


def load():
    print("\nLoad: `uptime` " + sh(["uptime"]).strip() + "\n")


QUIET = float(os.environ.get("QUIET", "0"))


def quiet():
    """With QUIET set, waits (at most ten minutes) for the one-minute load average to fall below
    it before a round starts: the machine is shared, and a round run beside a build is noise."""
    if QUIET <= 0:
        return
    for _ in range(60):
        if os.getloadavg()[0] < QUIET:
            return
        time.sleep(10)


def gen(src, name, consts, flags=(), weir=None):
    """Builds `src` with each `const NAME: T = v;` line rewritten as given, with `weir` (default
    WEIR); returns the binary."""
    weir = weir or WEIR
    text = open(os.path.join(HERE, src)).read()
    for k, v in consts.items():
        text, n = re.subn(r"^const %s: ([^=]+) = .*;$" % k, r"const %s: \1 = %s;" % (k, v), text,
                          flags=re.M)
        if n != 1:
            raise SystemExit("%s: no const %s" % (src, k))
    path = os.path.join(OUT, name + ".weir")
    binary = os.path.join(OUT, name)
    stamp, who = binary + ".weir-bin", "%s %d" % (weir, os.stat(weir).st_mtime_ns)
    if not (os.path.exists(path) and open(path).read() == text and os.path.exists(binary)
            and os.path.exists(stamp) and open(stamp).read() == who):
        open(path, "w").write(text)
        sh([weir, "build", "-O", *flags, "-o", binary, path])
        open(stamp, "w").write(who)
    return binary


def outcome(text):
    """The outcome value and the trace's labelled numbers (`say` puts one digit per event)."""
    value, nums = None, []
    for line in text.splitlines():
        if line.startswith("outcome: value "):
            value = int(line.split()[-1])
        elif line.startswith("trace:"):
            for t in line[6:].strip().split(", "):
                if t.isdigit() and nums:
                    nums[-1][1] += t
                elif t:
                    nums.append([t, ""])
    return value, [(l, int(v)) for l, v in nums if v]


def perf(cmd, events):
    """Runs `cmd` under perf stat; its stdout and the counts of `events`, each summed over its
    counted lines by bench/perf_counted.sh (a hybrid CPU prints one per PMU)."""
    with tempfile.NamedTemporaryFile("r", suffix=".perf") as f:
        out = sh(["perf", "stat", "-x,", "-o", f.name, "-e", ",".join(events), "--", *cmd])
        counted = sh([os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "perf_counted.sh"),
                      *events], stdin=f)
    return out, dict(zip(events, map(float, counted.split())))


def med(xs, fmt="%.1f"):
    return (fmt + " [" + fmt + "–" + fmt + "]") % (statistics.median(xs), min(xs), max(xs))


def table(head, rows):
    print("| " + " | ".join(head) + " |")
    print("|" + "---|" * len(head))
    for r in rows:
        print("| " + " | ".join(str(c) for c in r) + " |")


# Thread placements: (label, threads, cpu list). CCD 0 is CPUs 0-7, CCD 1 is 8-15 (SMT siblings
# 16-31 unused).
PLACES = [
    ("1", 1, "0"),
    ("2 same CCD", 2, "0,1"),
    ("2 cross CCD", 2, "0,8"),
    ("4 same CCD", 4, "0-3"),
    ("4 cross CCD", 4, "0,1,8,9"),
    ("8 same CCD", 8, "0-7"),
    ("8 cross CCD", 8, "0-3,8-11"),
    ("16 both CCDs", 16, "0-15"),
]


def cpulist(spec):
    cpus = []
    for part in spec.split(","):
        a, _, b = part.partition("-")
        cpus.extend(range(int(a), int(b or a) + 1))
    return ",".join(map(str, cpus))


# ---------------------------------------------------------------------------------------------
# probe

def probe():
    print("## Probe: where the blocks are\n")
    rows = []
    for label, consts in [("std's placement (heap records)", {}),
                          ("slab16 (consecutive records)", {"PIN_SLAB": 1})]:
        b = gen("lockfree.weir", "probe-%d" % len(rows),
                dict(THREADS=16, PROBE=1, MODE=0, **consts))
        _, nums = outcome(sh(["taskset", "-c", "0-15", b]))
        nums = [(l, v) for l, v in nums if l in ("map", "pin", "size")]
        size = dict(nums)["size"]
        mp = dict(nums)["map"]
        pins = [v for l, v in nums if l == "pin"]
        # `epoch`, `pins`, `limbo`: bytes 16 to 40 of the header (HPAD 0), as in std's.
        hot = {w: {(mp + 16) // w, (mp + 39) // w} for w in (64, 128)}
        for w in (64, 128):
            lines = [p // w for p in pins]
            shared = sum(1 for i, x in enumerate(lines) if lines.count(x) > 1)
            with_hdr = sum(1 for x in lines if x in hot[w])
            rows.append((label, w, len(pins), shared, with_hdr,
                         ", ".join(str(p % w) for p in pins)))
        rows.append((label, "header", "", "", "",
                     "%d bytes at %d mod 64 (`epoch`, `pins`, `limbo` at %d to %d)"
                     % (size, mp % 64, (mp + 16) % 64, (mp + 39) % 64)))
    print("16 `par` branches each pinned at once (`PROBE 1`), then every record's address:\n")
    table(["records", "line bytes", "records", "records sharing a line with another record",
           "records on a line of the header's hot words", "address mod line bytes, list order"], rows)
    print()
    b = gen("hashmap.weir", "probe-map", dict(PROBE=1, ROUNDS=1, LOOKUPS=0))
    _, nums = outcome(sh([b]))
    offs = [v for l, v in nums if l == "tags"]
    print("std::map's tag buffers over one growing round (`malloc`, TAG_OFF 64), address mod 64, "
          "in allocation order: " + ", ".join(map(str, offs)) + "\n")


# ---------------------------------------------------------------------------------------------
# falseshare

SPREAD_GRANULES = (64, 128, 256, 4096, 0)


def falseshare():
    print("## C reference: false sharing on this machine\n")
    binary = os.path.join(OUT, "falseshare")
    sh([CC, "-O2", "-pthread", "-o", binary, os.path.join(HERE, "falseshare.c")])
    iters = os.environ.get("FS_ITERS", "5000000")
    configs = [(m, s, p) for m in ("atomic", "store") for s in (8, 64, 128) for p in PLACES]
    configs += [("spread", g, p) for g in SPREAD_GRANULES for p in PLACES]
    res = {c: [] for c in configs}
    load()
    for _ in range(RUNS):
        quiet()
        for m, s, p in configs:
            n = iters if m != "spread" else os.environ.get("FS_SPREAD_ITERS", "20000000")
            out = sh(["taskset", "-c", p[2], binary, m, str(s), cpulist(p[2]), n])
            res[(m, s, p)].append(float(out))
    for m in ("atomic", "store"):
        print("`%s` increments, ns per increment (median thread), %s runs:\n" % (m, RUNS))
        table(["threads"] + ["`struct c%d`" % s for s in (8, 64, 128)],
              [[p[0]] + [med(res[(m, s, p)], "%.2f") for s in (8, 64, 128)] for p in PLACES])
        print()
    print("`spread`: random plain increments over 2 MiB of 64-byte lines per thread (four times "
          "its L2), ns per increment (median thread), %s runs; the threads' lines interleaved in "
          "aligned granules of 64, 128, 256 or 4096 bytes, or one contiguous block each "
          "(\"contiguous\"):\n" % RUNS)
    table(["threads"] + [("granule %d" % g) if g else "contiguous" for g in SPREAD_GRANULES],
          [[p[0]] + [med(res[("spread", g, p)], "%.2f") for g in SPREAD_GRANULES]
           for p in PLACES])
    print()
    load()


# ---------------------------------------------------------------------------------------------
# lockfree

LF_VARIANTS = [
    # name, PIN_SLOTS, PIN_ALIGN, PIN_SLAB, (HPAD_A, HPAD_B, HPAD_C, HPAD_D), modes
    ("std", 1, 1, 0, (0, 0, 0, 0), "0123"),
    ("pad64", 4, 1, 0, (0, 0, 0, 0), "0123"),
    ("al64", 8, 64, 0, (0, 0, 0, 0), "0123"),
    ("al128", 16, 128, 0, (0, 0, 0, 0), "0123"),
    ("hdr64", 1, 1, 0, (56, 56, 56, 56), "0123"),
    ("hdr128", 1, 1, 0, (120, 120, 120, 120), "0123"),
    ("al64+hdr64", 8, 64, 0, (56, 56, 56, 56), "0123"),
    ("slab16", 1, 1, 1, (0, 0, 0, 0), "0123"),
    ("slab-al64", 4, 64, 1, (0, 0, 0, 0), "0123"),
    ("slab-al128", 8, 128, 1, (0, 0, 0, 0), "0123"),
    # Which word: `limbo` alone on its line, or `buckets` and `mask` apart from the three.
    ("limbo64", 1, 1, 0, (0, 0, 56, 56), "3"),
    ("reads64", 1, 1, 0, (56, 0, 0, 0), "3"),
]
LF_MODES = [(0, "pin and unpin", 2000000), (1, "pin, get", 2000000),
            (2, "pin, insert", 500000), (3, "pin, insert, remove; collect every 64", 500000)]
LF_EVENTS = ["cycles:u", "instructions:u", "ls_any_fills_from_sys.int_cache:u",
             "ls_any_fills_from_sys.ext_cache_local:u"]


def lockfree():
    print("## lockfree.weir: std::lockfree's map under `par`\n")
    modes = [m for m in LF_MODES if str(m[0]) in os.environ.get("LF_MODES", "0123")]
    configs = []
    for mode, _, ops in modes:
        for v in LF_VARIANTS:
            if str(mode) not in v[5]:
                continue
            for p in PLACES:
                b = gen("lockfree.weir", "lf-%d-%s-%d" % (mode, v[0], p[1]),
                        dict(THREADS=p[1], MODE=mode, OPS=ops, PIN_SLOTS=v[1], PIN_ALIGN=v[2],
                             PIN_SLAB=v[3], HPAD_A=v[4][0], HPAD_B=v[4][1], HPAD_C=v[4][2],
                             HPAD_D=v[4][3]))
                configs.append((mode, v[0], p, b, ops))
    res = {c[:3]: [] for c in configs}
    sums = {}
    load()
    for _ in range(RUNS):
        quiet()
        for mode, name, p, b, ops in configs:
            out, counts = perf(["taskset", "-c", p[2], b], LF_EVENTS)
            ns, nums = outcome(out)
            s = dict(nums)["sum"]
            if mode == 2 and s != p[1] * ops:
                raise SystemExit("lockfree mode 2 %s %s: sum %d" % (name, p[0], s))
            if mode == 1 and sums.setdefault(p[1], s) != s:
                raise SystemExit("lockfree mode 1 %s %s: sum %d" % (name, p[0], s))
            res[(mode, name, p)].append((ns / ops, counts, p[1] * ops))
    for mode, what, ops in modes:
        names = [v[0] for v in LF_VARIANTS if str(mode) in v[5]]
        print("### MODE %d: %s, %d ops per thread\n" % (mode, what, ops))
        print("Wall nanoseconds per op per thread (the `par` alone, `CLOCK_MONOTONIC`), %d runs:\n"
              % RUNS)
        table(["threads"] + names,
              [[p[0]] + [med([r[0] for r in res[(mode, n, p)]]) for n in names] for p in PLACES])
        print()
        print("Per op, whole process (`perf stat -e %s`; includes the prefill of 65536 keys), "
              "medians: user cycles / fills from another core's cache in the CCX / from the "
              "other CCX:\n" % ",".join(LF_EVENTS))
        rows = []
        for p in PLACES[2:]:
            row = [p[0]]
            for n in names:
                rs = res[(mode, n, p)]
                c = statistics.median(r[1]["cycles:u"] / r[2] for r in rs)
                ic = statistics.median(r[1]["ls_any_fills_from_sys.int_cache:u"] / r[2]
                                       for r in rs)
                xc = statistics.median(r[1]["ls_any_fills_from_sys.ext_cache_local:u"] / r[2]
                                       for r in rs)
                row.append("%.0f / %.2f / %.2f" % (c, ic, xc))
            rows.append(row)
        table(["threads"] + names, rows)
        print()
    load()


# ---------------------------------------------------------------------------------------------
# stdlockfree

def std_weirs():
    """STD_WEIRS: `name=path,…`, each a `weir` binary whose embedded std is measured (default
    `std=$WEIR`)."""
    spec = os.environ.get("STD_WEIRS", "std=" + WEIR)
    out = []
    for part in spec.split(","):
        name, _, path = part.partition("=")
        if not path:
            raise SystemExit("STD_WEIRS: expected name=path, got %r" % part)
        out.append((name, os.path.abspath(path)))
    return out


def stdlockfree():
    print("## stdlockfree.weir: the real std::lockfree under `par`, per std\n")
    weirs = std_weirs()
    threads = {int(t) for t in os.environ.get("SL_THREADS", "1,2,8,16").split(",")}
    places = [p for p in PLACES if p[1] in threads]
    modes = [m for m in LF_MODES if str(m[0]) in os.environ.get("LF_MODES", "0123")]
    configs = []
    for mode, _, ops in modes:
        for name, weir in weirs:
            for p in places:
                b = gen("stdlockfree.weir", "sl-%s-%d-%d" % (name, mode, p[1]),
                        dict(THREADS=p[1], MODE=mode, OPS=ops), weir=weir)
                configs.append((mode, name, p, b, ops))
    res = {c[:3]: [] for c in configs}
    sums = {}
    load()
    for _ in range(RUNS):
        quiet()
        for mode, name, p, b, ops in configs:
            out, counts = perf(["taskset", "-c", p[2], b], LF_EVENTS)
            ns, nums = outcome(out)
            s = dict(nums)["sum"]
            if mode == 2 and s != p[1] * ops:
                raise SystemExit("stdlockfree mode 2 %s %s: sum %d" % (name, p[0], s))
            if mode == 1 and sums.setdefault(p[1], s) != s:
                raise SystemExit("stdlockfree mode 1 %s %s: sum %d" % (name, p[0], s))
            res[(mode, name, p)].append((ns / ops, counts, p[1] * ops))
    names = [w[0] for w in weirs]
    for mode, what, ops in modes:
        print("### MODE %d: %s, %d ops per thread\n" % (mode, what, ops))
        print("Wall nanoseconds per op per thread (the `par` alone, `CLOCK_MONOTONIC`), %d runs:\n"
              % RUNS)
        table(["threads"] + names,
              [[p[0]] + [med([r[0] for r in res[(mode, n, p)]]) for n in names] for p in places])
        print()
        print("Per op, whole process (`perf stat -e %s`; includes the prefill of 65536 keys and "
              "the map's drop, which frees every node left), medians: user cycles / fills from "
              "another core's cache in the CCX / from the other CCX:\n" % ",".join(LF_EVENTS))
        rows = []
        for p in places:
            row = [p[0]]
            for n in names:
                rs = res[(mode, n, p)]
                c = statistics.median(r[1]["cycles:u"] / r[2] for r in rs)
                ic = statistics.median(r[1]["ls_any_fills_from_sys.int_cache:u"] / r[2]
                                       for r in rs)
                xc = statistics.median(r[1]["ls_any_fills_from_sys.ext_cache_local:u"] / r[2]
                                       for r in rs)
                row.append("%.0f / %.2f / %.2f" % (c, ic, xc))
            rows.append(row)
        table(["threads"] + names, rows)
        print()
    load()


# ---------------------------------------------------------------------------------------------
# simd

SIZES = [("16 KiB (L1)", 16384, 1 << 34), ("256 KiB (L2)", 262144, 1 << 33),
         ("8 MiB (L3)", 8388608, 1 << 32), ("256 MiB (DRAM)", 268435456, 1 << 31)]
OFFS = [0, 8, 16, 32, 48]
SIMD_CPU = os.environ.get("SIMD_CPU", "2")


def simd():
    print("## simd: `Simd<u8, N>` loads at offsets from a 64-aligned base\n")
    c16 = os.path.join(OUT, "simd-c16")
    c32 = os.path.join(OUT, "simd-c32")
    sh([CC, "-O2", "-DWIDTH=16", "-o", c16, os.path.join(HERE, "simd.c")])
    sh([CC, "-O2", "-DWIDTH=32", "-mavx2", "-o", c32, os.path.join(HERE, "simd.c")])
    configs = []
    for kernel in (0, 1):
        for sname, size, total in SIZES:
            reps = max(1, total // size)
            for off in OFFS:
                for lang, width in (("weir", 16), ("weir", 32), ("c", 16), ("c", 32)):
                    if lang == "weir":
                        flags = ("--target-cpu", "native") if width == 32 else ()
                        b = gen("simd.weir", "simd-%d-%d-%d-%d" % (width, kernel, size, off),
                                dict(SIZE=size, OFF=off, REPS=reps, KERNEL=kernel, WIDTH=width,
                                     W2=2 * width, W3=3 * width, STEP=4 * width), flags)
                        cmd = [b]
                    else:
                        cmd = [c16 if width == 16 else c32, str(size), str(off), str(reps),
                               str(kernel)]
                    configs.append((kernel, sname, off, lang, width, cmd, size * reps))
    res = {c[:5]: [] for c in configs}
    checks = {}
    load()
    for _ in range(RUNS):
        quiet()
        for kernel, sname, off, lang, width, cmd, nbytes in configs:
            out, counts = perf(["taskset", "-c", SIMD_CPU, *cmd], ["cycles", "task-clock"])
            if lang == "weir":
                ns, nums = outcome(out)
                check = dict(nums)["check"]
            else:
                check, ns = map(int, out.split())
            key = (kernel, sname, off, width)
            if checks.setdefault(key, check) != check:
                raise SystemExit("simd %s: weir and C disagree: %s" % (key, check))
            ghz = counts["cycles"] / (counts["task-clock"] * 1e6)
            res[(kernel, sname, off, lang, width)].append((nbytes / ns, nbytes / ns / ghz))
    for kernel, what in ((0, "sum (`+%`, `paddb`)"), (1, "compare (`simd_eq`, `to_bits`)")):
        print("### Kernel %d: %s; bytes per cycle (cycles from `perf stat`'s cycles over its "
              "task-clock), %d runs, CPU %s\n" % (kernel, what, RUNS, SIMD_CPU))
        for lang, width in (("weir", 16), ("c", 16), ("weir", 32), ("c", 32)):
            label = "Weir `Simd<u8, %d>`" % width if lang == "weir" else \
                "C `%s`" % ("_mm_loadu_si128" if width == 16 else "_mm256_loadu_si256")
            if width == 32:
                label += " (AVX2)"
            print(label + ":\n")
            table(["size"] + ["offset %d" % o for o in OFFS],
                  [[s[0]] + [med([r[1] for r in res[(kernel, s[0], o, lang, width)]], "%.2f")
                             for o in OFFS] for s in SIZES])
            print()
    load()


# ---------------------------------------------------------------------------------------------
# hashmap

MAP_OFFS = [64, 0, 16, 32, 48, 8, 56]


def hashmap():
    print("## hashmap: std::map with its tags placed\n")
    configs = [(off, gen("hashmap.weir", "map-%d" % off, dict(TAG_OFF=off))) for off in MAP_OFFS]
    res = {off: [] for off, _ in configs}
    checks = set()
    load()
    for _ in range(RUNS):
        quiet()
        for off, b in configs:
            out, counts = perf(["taskset", "-c", SIMD_CPU, b],
                               ["cycles:u", "instructions:u", "L1-dcache-load-misses:u"])
            v, nums = outcome(out)
            checks.add(dict(nums)["check"])
            res[off].append(((v >> 32) / 1e6, (v & 0xffffffff) / 1e6, counts))
    if len(checks) != 1:
        raise SystemExit("hashmap: checksums differ: %s" % checks)
    print("6 rounds of 700000 inserts into a map growing from empty, each followed by 700000 "
          "hits and 700000 misses; %d runs, CPU %s; counters for the whole process, in millions:\n"
          % (RUNS, SIMD_CPU))
    rows = []
    for off in MAP_OFFS:
        rs = res[off]
        label = "64 (`malloc`'s placement, std today)" if off == 64 else str(off)
        rows.append([label, med([r[0] for r in rs]), med([r[1] for r in rs]),
                     med([r[2]["cycles:u"] / 1e6 for r in rs]),
                     "%.1f" % statistics.median(r[2]["instructions:u"] / 1e6 for r in rs),
                     "%.2f" % statistics.median(r[2]["L1-dcache-load-misses:u"] / 1e6 for r in rs)])
    table(["tag buffer offset mod 64", "insert ms", "lookup ms", "Mcycles", "Minstr",
           "L1d load misses"], rows)
    print()
    load()


SECTIONS = {"probe": probe, "falseshare": falseshare, "lockfree": lockfree,
            "stdlockfree": stdlockfree, "simd": simd, "hashmap": hashmap}
# results.md's sections; `stdlockfree` runs only when named (it compares std trees, decision 3876).
DEFAULT = ["probe", "falseshare", "lockfree", "simd", "hashmap"]

if __name__ == "__main__":
    for name in sys.argv[1:] or DEFAULT:
        SECTIONS[name]()
        sys.stdout.flush()
