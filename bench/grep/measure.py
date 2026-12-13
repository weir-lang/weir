#!/usr/bin/env python3
"""bench/grep's measurements (README.md): run by run.sh, which prepares the tools and corpora.

    measure.py OUT ROOT

reads its tools, corpora and settings from the environment run.sh exports and prints markdown.
First what one open costs by each of the two calls (`opens`, on the Linux tree's files and
directories, at one thread and at JOBS): `openat`, the other tools' call and std::fs's for a
single name beneath a directory it holds, and `openat2(RESOLVE_BENEATH)`, std::fs's for a longer
path; the difference times the `openat2` calls a wgrep run makes (counted by `strace -f`) is its
*open penalty*, stated in each one-thread wgrep row. Then, for every corpus and case: at one
thread each tool's user instructions and cycles, kernel cycles and context switches (`perf
stat`), its peak resident set and its wall time; at each count of THREADS the same wall time
(hyperfine, the tools of a case interleaved round by round), every tool given `-j` that count on
that many cpus of CPUSET, with wgrep-native's `openat2` calls and its waits for work and jobs
handed over (`--stats`); and each tool's sorted-output hash against ripgrep's. Exits 1 when
wgrep's output differs from ripgrep's.
"""
import hashlib
import json
import os
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile

OUT, ROOT = sys.argv[1], sys.argv[2]
ENV = os.environ
PIN = ENV["PIN"]
PIPE = ENV["PIPE"]
CPUSET = ENV["CPUSET"]
JOBS = int(ENV["JOBS"])


def cpu_list(spec):
    out = []
    for part in spec.split(","):
        lo, _, hi = part.partition("-")
        out += range(int(lo), int(hi or lo) + 1)
    return sorted(out)


CPUS = cpu_list(CPUSET)
# The thread counts of the many-thread table: THREADS, else 2, 4 and 8 below the cpu count, and
# JOBS. A run of `k` threads gets CPUSET's first `k` cpus, whole cores when CPUSET lists them first.
THREADS = sorted({int(k) for k in ENV.get("THREADS", "").split()}
                 or {k for k in (2, 4, 8) if k < len(CPUS)} | {JOBS})


def cpus_for(jobs):
    return ",".join(str(c) for c in CPUS[:jobs]) if jobs < len(CPUS) else CPUSET


ROUNDS = int(ENV["ROUNDS"])
RUNS = int(ENV["RUNS"])
PERF_RUNS = int(ENV["PERF_RUNS"])
ONLY = ENV.get("ONLY", "").split()
ONLY_CORPUS = ENV.get("CORPORA", "").split()
COUNTED = os.path.join(ROOT, "bench", "perf_counted.sh")
EVENTS = ["instructions:u", "cycles:u", "cycles:k", "context-switches"]

# Which entries of a tree a case searches: every one (`--no-ignore --hidden`); what the ignore
# files leave and no hidden name, `.gitignore` read whether or not the tree is a repository
# (`--no-require-git`, since the `linux` and `weir` corpora are none); or what they leave in a
# git checkout, `.gitignore` read because it is one (both tools' defaults). None from outside
# the tree; GNU grep has no such mode and sits the last two out.
EVERYTHING = "everything"
IGNORING = "ignoring"
IN_REPOSITORY = "in-repository"
FILTERS = {
    EVERYTHING: {"rg": ["--no-ignore", "--hidden"], "wgrep": ["--no-ignore", "--hidden"]},
    IGNORING: {"rg": ["--no-require-git", "--no-ignore-global", "--no-ignore-parent"],
               "wgrep": ["--no-require-git"]},
    IN_REPOSITORY: {"rg": ["--no-ignore-global", "--no-ignore-parent"], "wgrep": []},
}

# A case: its name, the flags every tool takes, the flag GNU grep needs besides, its pattern in
# each corpus (`None`: the case lists files and has no pattern), and which entries it searches.
CASES = [
    ("literal", [], [], {"linux": "fn ", "weir": "fn ", "big": "fn ", "rust-src": "fn "}, EVERYTHING),
    ("rare", [], [], {"linux": "PM_SUSPEND_MAX", "weir": "R-FrameAlloc", "big": "PM_SUSPEND_MAX",
                      "rust-src": "PhantomData"}, EVERYTHING),
    ("no-match", [], [], {"linux": "zqjxwv", "weir": "zqjxwv", "big": "zqjxwv", "rust-src": "zqjxwv"}, EVERYTHING),
    ("count", ["-c"], [], {"linux": "fn ", "weir": "fn ", "big": "fn ", "rust-src": "fn "}, EVERYTHING),
    ("files-with-matches", ["-l"], [], {"linux": "fn ", "weir": "fn "}, EVERYTHING),
    ("alternation", [], ["-E"], {"linux": "TODO|FIXME|XXX", "weir": "TODO|FIXME|XXX",
                                 "big": "TODO|FIXME|XXX", "rust-src": "TODO|FIXME|XXX"}, EVERYTHING),
    ("case-insensitive", ["-i"], [], {"linux": "spinlock_t", "weir": "handler", "big": "spinlock_t",
                                      "rust-src": "result"}, EVERYTHING),
    ("regex", [], ["-E"], {"linux": r"\w+_probe\(", "weir": r"\w+_at\(", "big": r"\w+_probe\(",
                           "rust-src": r"\w+_at\("}, EVERYTHING),
    ("regex-dense", ["-c"], ["-E"], {"linux": r"\w+\(", "weir": r"\w+\(", "big": r"\w+\(", "rust-src": r"\w+\("}, EVERYTHING),
    ("files", ["--files"], [], {"linux": None, "weir": None}, EVERYTHING),
    ("ignoring", [], [], {"linux": "fn ", "weir": "fn "}, IGNORING),
    ("ignoring-files", ["--files"], [], {"linux": None, "weir": None}, IGNORING),
    ("ignoring-git", [], [], {"weir-git": "fn "}, IN_REPOSITORY),
]

# A corpus: its name, the directory the tools run in, and the path they are given (`.` for a
# tree, searched whole; a file's name for one file).
CORPORA = [
    ("linux", ENV["LINUX"], "."),
    ("weir", ENV["REPO"], "."),
    ("weir-git", ENV["REPO_GIT"], "."),
    ("big", ENV["FILES"], "linux-c.txt"),
    ("rust-src", ENV["FILES"], "rust-src.txt"),
]


def ripgrep(binary):
    def argv(flags, pattern, path, jobs, walk):
        a = [binary] + FILTERS[walk]["rg"] + ["-j", str(jobs)] + flags
        return a + ([pattern, path] if pattern is not None else [path])
    return argv


def wgrep(binary):
    def argv(flags, pattern, path, jobs, walk):
        a = [binary, "-j", str(jobs)] + FILTERS[walk]["wgrep"] + flags
        return a + ([pattern, path] if pattern is not None else [path])
    return argv


def gnu_grep(binary):
    def argv(flags, pattern, path, jobs, walk):
        if pattern is None or jobs != 1 or walk != EVERYTHING:
            return None
        return [binary] + (["-r"] if path == "." else []) + flags + [pattern, path]
    return argv


# The tools in the tables' order; `parity` is whether a tool's output is held to ripgrep's (GNU
# grep names a binary file where ripgrep warns, so it is only timed).
TOOLS = [
    ("rg", ripgrep(ENV["RG"]), True),
    ("bgrep", ripgrep(ENV["BGREP"]), True),
    ("grep", gnu_grep(ENV["GREP"]), False),
    ("wgrep", wgrep(os.path.join(OUT, "baseline", "wgrep")), True),
    ("wgrep-native", wgrep(os.path.join(OUT, "native", "wgrep")), True),
]


def argv_of(tool, case, corpus, jobs):
    _, make, _ = tool
    _, flags, grep_flags, patterns, walk = case
    name, _, path = corpus
    if name not in patterns:
        return None
    extra = grep_flags if tool[0] == "grep" else []
    return make(flags + extra, patterns[name], path, jobs, walk)


def pipeline(argv, jobs):
    """The shell command hyperfine times: the tool on its cpus, its output counted on others."""
    if jobs == 1:
        return "taskset -c %s %s | taskset -c %s wc -c" % (PIN, shlex.join(argv), PIPE)
    return "taskset -c %s %s | taskset -c %s wc -c" % (cpus_for(jobs), shlex.join(argv), CPUSET)


def hyperfine(command, cwd, warmup):
    """The wall-clock seconds of RUNS runs of `command`, and each run's peak resident set in
    KiB (hyperfine's, the largest of the shell's children: the tool, or `wc` if it is larger),
    or no sizes from a hyperfine that does not report them."""
    with tempfile.NamedTemporaryFile("r", suffix=".json") as f:
        r = subprocess.run(
            ["hyperfine", "-S", "--style", "none", "-i", "--warmup", str(warmup), "--runs", str(RUNS),
             "--export-json", f.name, command],
            cwd=cwd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
        if r.returncode != 0:
            sys.exit("measure.py: hyperfine failed on `%s`: %s" % (command, r.stderr))
        result = json.load(f)["results"][0]
    if "measurements" in result:
        runs = result["measurements"]
        return ([m["time_wall_clock"]["value"] for m in runs],
                [m["memory_peak_resident"]["value"] / 1024 for m in runs if "memory_peak_resident" in m])
    return result["times"], result.get("memory_usage_byte", [])


def sorted_hash(argv, cwd):
    """The sha256 of the tool's output lines, sorted bytewise, and their count."""
    out = subprocess.run(argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL).stdout
    lines = sorted(out.split(b"\n"))
    return hashlib.sha256(b"\n".join(lines)).hexdigest()[:12], out.count(b"\n")


def counted(argv, cwd):
    """EVENTS' counts of one run under `perf stat`, pinned, its output counted on another cpu
    (bench/perf_counted.sh sums a hybrid CPU's lines)."""
    with tempfile.NamedTemporaryFile("r", suffix=".perf") as f:
        tool = subprocess.Popen(
            ["taskset", "-c", PIN, "perf", "stat", "-x,", "-o", f.name, "-e", ",".join(EVENTS), "--"] + argv,
            cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        sink = subprocess.Popen(["taskset", "-c", PIPE, "wc", "-c"], stdin=tool.stdout, stdout=subprocess.DEVNULL)
        tool.stdout.close()
        tool.wait()
        sink.wait()
        r = subprocess.run([COUNTED] + EVENTS, stdin=f, stdout=subprocess.PIPE, text=True)
        if r.returncode != 0:
            sys.exit("measure.py: no counts for `%s`" % shlex.join(argv))
    return [float(x) for x in r.stdout.split()]


def walk(top):
    """The files and directories beneath `top` that wgrep opens (links are neither), as paths
    relative to it, directories first in each."""
    files, dirs = [], []
    stack = [""]
    while stack:
        d = stack.pop()
        with os.scandir(os.path.join(top, d) if d else top) as it:
            for e in it:
                p = os.path.join(d, e.name) if d else e.name
                if e.is_dir(follow_symlinks=False):
                    dirs.append(p)
                    stack.append(p)
                elif e.is_file(follow_symlinks=False):
                    files.append(p)
    return files, dirs


def opens(paths, cwd, cpus, threads):
    """`opens` over `paths`: {call: (opened, wall ms, cpu ms, voluntary switches)}."""
    r = subprocess.run(["taskset", "-c", cpus, os.path.join(OUT, "opens"), str(threads)], cwd=cwd,
                       input="\n".join(paths) + "\n", stdout=subprocess.PIPE, text=True, check=True)
    out = {}
    for line in r.stdout.splitlines():
        call, _, n, wall, cpu, switches = line.split()
        out[call] = (int(n), float(wall), float(cpu), int(switches))
    return out


def spread(v):
    m = statistics.median(v)
    return m, (max(v) - min(v)) / m * 100 if m else 0.0


def cell(times):
    if not times:
        return "n/a"
    m, s = spread(times)
    return "%.1f ±%.0f%%" % (m * 1e3, s)


# What one `openat2` costs past one `openat`, in ms, at one thread and at JOBS: the medians of
# three runs over the Linux tree's files and directories.
linux_files, linux_dirs = walk(ENV["LINUX"])
paths = linux_files + linux_dirs
penalty = {}
print("### Opening every file and directory of the Linux tree\n")
print("`opens.c`: the call the other tools open a path with, and std::fs's; the median of three "
      "runs, one thread on cpu %s, %d on cpus %s.\n" % (PIN, JOBS, CPUSET))
print("| call | threads | paths | wall ms | cpu ms | voluntary context switches |")
print("|---|---:|---:|---:|---:|---:|")
for threads, cpus in ((1, PIN), (JOBS, CPUSET)):
    runs = [opens(paths, ENV["LINUX"], cpus, threads) for _ in range(3)]
    for call in ("openat", "openat2-beneath"):
        n = runs[0][call][0]
        wall, cpu, sw = (statistics.median(r[call][i] for r in runs) for i in (1, 2, 3))
        print("| `%s` | %d | %d | %.1f | %.1f | %d |" % (call, threads, n, wall, cpu, sw))
    diff = statistics.median(r["openat2-beneath"][1] - r["openat"][1] for r in runs)
    penalty[threads] = max(diff, 0.0) / len(paths)
print("\nOpen penalty: %.2f µs an open at one thread, %.2f µs at %d (wall, `openat2` less `openat`, "
      "over %d paths).\n" % (penalty[1] * 1e3, penalty[JOBS] * 1e3, JOBS, len(paths)))


STRACE = shutil.which("strace")


def openat2_calls(argv, cpus, cwd):
    """How many `openat2` calls one run of `argv` on `cpus` makes (`strace -f -c`): the paths
    std::fs opens by more than one name, which a wgrep run hands between threads; `None` with no
    strace."""
    if STRACE is None:
        return None
    with tempfile.NamedTemporaryFile("r", suffix=".strace") as f:
        subprocess.run(["taskset", "-c", cpus, STRACE, "-f", "-c", "-e", "trace=openat2", "-o", f.name] + argv,
                       cwd=cwd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        for line in f:
            words = line.split()
            if words and words[-1] == "openat2":
                return int(words[3])
    return 0


def penalty_cells(calls, per_open, wall_ms):
    """A wgrep row's `openat2` calls, their penalty in ms and its wall time less it."""
    if calls is None:
        return "n/a | n/a | n/a"
    pen = calls * per_open
    return "%d | %.1f | %.1f" % (calls, pen, wall_ms - pen)


def waits(argv, cpus, cwd):
    """wgrep's `--stats` for one run of `argv` on `cpus`: its threads' waits for work and the jobs
    they handed over."""
    r = subprocess.run(["taskset", "-c", cpus] + argv[:1] + ["--stats"] + argv[1:], cwd=cwd,
                       stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    words = r.stderr.split()
    if "waits" not in words:
        return "n/a | n/a"
    return "%s | %s" % (words[words.index("waits") - 1], words[words.index("jobs") - 1])


status = 0
for corpus in CORPORA:
    name, cwd, path = corpus
    if ONLY_CORPUS and name not in ONLY_CORPUS:
        continue
    threads = [1] + [k for k in THREADS if k != 1] if path == "." else [1]
    ones, manys, parities = [], [], []
    for case in CASES:
        if (ONLY and case[0] not in ONLY) or name not in case[3]:
            continue
        # Parity, on the cpu set's threads.
        want = None
        same = []
        for tool in TOOLS:
            argv = argv_of(tool, case, corpus, JOBS)
            if argv is None or not tool[2]:
                continue
            got = sorted_hash(["taskset", "-c", CPUSET] + argv, cwd)
            if want is None:
                want = got
            if got != want:
                same.append("%s **differs** (%s, %d lines)" % (tool[0], got[0], got[1]))
                if tool[0].startswith("wgrep"):
                    status = 1
        parities.append("| %s | %s | %d | %s |" % (case[0], want[0], want[1], "; ".join(same) or "all the same"))
        # Wall time: the tools of a case one after another, the order turned each round.
        walls, sizes = {}, {}
        for jobs in threads:
            tools = [t for t in TOOLS if argv_of(t, case, corpus, jobs) is not None]
            times = {t[0]: [] for t in tools}
            mems = {t[0]: [] for t in tools}
            for k in range(ROUNDS):
                order = tools[k % len(tools):] + tools[:k % len(tools)]
                if k % 2:
                    order.reverse()
                for t in order:
                    command = pipeline(argv_of(t, case, corpus, jobs), jobs)
                    wall, mem = hyperfine(command, cwd, 1 if k == 0 else 0)
                    times[t[0]] += wall
                    mems[t[0]] += mem
            walls[jobs] = times
            if jobs == 1:
                sizes = mems
        # perf stat and peak resident set, one thread; the wall time beside them.
        for tool in TOOLS:
            argv = argv_of(tool, case, corpus, 1)
            if argv is None:
                continue
            runs = [counted(argv, cwd) for _ in range(PERF_RUNS)]
            med = [statistics.median(r[i] for r in runs) for i in range(len(EVENTS))]
            rss = "%.1f" % (statistics.median(sizes[tool[0]]) / 1024) if sizes[tool[0]] else "n/a"
            wall = walls[1][tool[0]]
            if tool[0].startswith("wgrep"):
                tail = penalty_cells(openat2_calls(argv, PIN, cwd), penalty[1], statistics.median(wall) * 1e3)
            else:
                tail = "— | — | —"
            ones.append("| %s | %s | %.1f | %.1f | %.1f | %d | %s | %s | %s |" % (
                case[0], tool[0], med[0] / 1e6, med[1] / 1e6, med[2] / 1e6, med[3], rss, cell(wall), tail))
        for jobs in threads[1:]:
            t = walls[jobs]
            best = min(statistics.median(t[x]) for x in ("rg", "bgrep"))
            native = statistics.median(t["wgrep-native"])
            argv = argv_of(TOOLS[-1], case, corpus, jobs)
            calls = openat2_calls(argv, cpus_for(jobs), cwd)
            manys.append("| %s | %d | %s | %s | %s | %s | %s | %s | %.2f |" % (
                case[0], jobs, cell(t["rg"]), cell(t["bgrep"]), cell(t["wgrep"]), cell(t["wgrep-native"]),
                "n/a" if calls is None else calls, waits(argv, cpus_for(jobs), cwd), native / best))
    if not ones:
        continue
    print("### %s (`%s` in `%s`)\n" % (name, path, cwd))
    print("One thread (`-j1`, GNU grep has one): perf stat counts, medians of %d runs (millions; context "
          "switches); peak RSS, the median over the wall-time runs; wall ms, the median of %d runs (%d rounds of %d, the tools interleaved) "
          "and their spread, (max − min) / median; for wgrep, the `openat2` calls of one run, their open "
          "penalty and the wall time less it.\n" % (PERF_RUNS, ROUNDS * RUNS, ROUNDS, RUNS))
    print("| case | tool | instructions:u M | cycles:u M | cycles:k M | context switches | peak RSS MiB "
          "| wall ms | openat2 calls | open penalty ms | wall less penalty ms |")
    print("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    print("\n".join(ones))
    if manys:
        print("\n%s threads, each count `k` on the first `k` cpus of %s, every tool with `-j k`: wall ms as "
              "above; wgrep-native's `openat2` calls in one run (a directory is handed between threads "
              "open, so only a PATH or a directory past 64 levels is opened by its path), and its "
              "threads' waits for work and jobs handed over (`--stats`, one run); `ratio` is "
              "wgrep-native over the faster of rg and bgrep.\n" % (", ".join(str(k) for k in threads[1:]), CPUSET))
        print("| case | threads | rg | bgrep | wgrep | wgrep-native | openat2 calls | waits | handed | ratio |")
        print("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
        print("\n".join(manys))
    print("\nOutput, sorted, against ripgrep's (sha256, first 12 digits; lines), at %d threads.\n" % JOBS)
    print("| case | rg | lines | others |")
    print("|---|---|---:|---|")
    print("\n".join(parities))
    print()
    sys.stdout.flush()
sys.exit(status)
