#!/usr/bin/env python3
"""`just land`'s cpu hand-out (decisions 12350, 16347): which queued job starts on which cpus, and
which running one takes freed ones, as a pure function over plain data.

`plan` reads the state on standard input, one fact a line, and prints what to do:

    mask <cpus> <cpus per core>       the caller's affinity mask
    free <cpu,cpu> <cpu,cpu> ...      the free cpus, a core's together, in the mask's order
    pending <CPU-s>                   work recorded for jobs not queued yet (unbuilt binaries)
    queue <id> <CPU-s|-> <longest case, s|->     a queued job, in the order queued
    run <id> <CPU-s|-> <longest|-> <cpu,cpu/cpu,cpu/...> <workers> <CPU-s spent> <cpus used|->
                                      a running one: the cores it holds, and what `watch` saw of it

    take <id> <cpu,cpu,...>           from one that does not use them
    start <id> <cpu,cpu,...> <workers>
    grow <id> <cpu,cpu,...>

What a job spent and its longest case are the last landing's (CPU-s `-` when unknown: taken as the
costliest known). A job runs a case on each cpu it holds and takes freed ones, first up to
the width it was started for (`workers`), then, once nothing is queued, past it. A longest case is
known of a job whose cases go through `par_map` (tests/common/) or scripts/matrices.py, which look
at their cpus between cases; what else a binary runs, it runs on `workers` threads.

`watch <s> <id>=<pid>...` looks at the jobs for that long, every few seconds, and prints for each
`<id> <CPU-s spent> <cpus used>`: what it and all it started have spent since it began, and the cpus'
worth that they ran meanwhile or, where more, the threads that were ready to. So one that waits for
a busy host is not taken for one that waits for a disk, a clock or its last case.

`replay` reads `<job> <recorded CPU-s> [<its longest case, s>|- [<CPU-s it takes> [<cpus it uses at
most>]]]` lines and
prints, for widths fixed at the start and for this hand-out, the makespan and idle cpu-seconds of
those jobs on 12, 24 and 32 cpus and on 24 of which other steps hold 8 for the first 300 s; it
exits 1 when this one misses its bound. `short` prints the CPU-s up to which a suite is a short one, and those that
run with them.
"""

import math
import os
import sys
import time
from dataclasses import dataclass


# What a suite spent and is yet a short one, in CPU-seconds: 28 of 41 test binaries, 3 % of the work,
# most of what a change breaks. They run before any long one starts, so the cheap failures of a
# landing are known in its first minutes.
SHORT = 650.0
# With them runs what finds the commonest fault of a merge, whatever it costs.
EARLY = ("t:selfhost_lines",)
# How often the running jobs are looked at, in seconds.
TICK = 30.0


@dataclass(frozen=True)
class Job:
    id: str
    cost: float | None
    longest: float | None

    @property
    def short(self) -> bool:
        return self.id in EARLY or self.id.startswith("t:") and self.cost is not None and self.cost <= SHORT


@dataclass(frozen=True)
class Held:
    job: Job
    cores: tuple[tuple[int, ...], ...]
    workers: int
    spent: float
    # The cpus' worth it used of late, None before it was first looked at.
    use: float | None

    @property
    def cpus(self) -> int:
        return sum(map(len, self.cores))

    @property
    def hungry(self) -> bool:
        """Whether it uses what it holds: another cpu is of use to it."""
        return self.use is None or self.use >= 0.75 * self.cpus


@dataclass(frozen=True)
class State:
    mask: int
    per_core: int
    free: tuple[tuple[int, ...], ...]
    pending: float
    queued: tuple[Job, ...]
    running: tuple[Held, ...]


def plan(s: State, widen: bool = True) -> list[tuple]:
    """Each job's width is its share of the mask in proportion to its CPU-s among all the work
    left, whole cores up: jobs started together end together, and a job started while other
    steps hold part of its width takes their cpus once they are freed. Running test
    binaries short of their width are topped up first (the most work left a cpu first); then queued
    jobs start, first those a single case outlasts the rest of, the longest first (no width
    shortens it), then the costliest, each once half its width is free, and behind one that
    cannot, only on its whole width, so no cpu idles while a job waits. While a short suite is
    queued only short ones start, their widths shares of the short ones' work. With none queued or
    pending, cpus still free go a core at a time to the running job with the most work left a
    cpu: a recorded cost can be several times the real one, and the width it gave is then wrong
    until the job ends. One that uses less than it holds, a suite down to its last case or one that
    waits for its disk, keeps what it uses and a quarter more, where another can use the rest."""
    jobs = [j for j in s.queued] + [h.job for h in s.running]
    unknown = max((j.cost for j in jobs if j.cost is not None), default=1.0)

    def cost(j: Job) -> float:
        return unknown if j.cost is None else j.cost

    left = {h.job.id: max(0.0, cost(h.job) - h.spent) for h in s.running}
    cores = s.mask // s.per_core
    # The short ones, then, once each of them runs, what else is queued.
    first = tuple(j for j in s.queued if j.short) if widen else ()
    rest = tuple(j for j in s.queued if j not in first)
    free = list(s.free)
    out = []

    def claim(n: int) -> tuple[int, ...]:
        got: list[int] = []
        while free and len(got) < n:
            got += free.pop(0)
        return tuple(got)

    kept = {}
    for h in s.running if widen else ():
        keep = math.ceil((h.use or 0) * 1.25 / s.per_core) or 1
        others = s.queued or any(o.hungry for o in s.running if o is not h)
        if h.use is not None and keep < len(h.cores) and others:
            kept[h.job.id] = sum(map(len, h.cores[:keep]))
            free += h.cores[keep:]
            out.append(("take", h.job.id, tuple(c for core in h.cores[keep:] for c in core)))
    short = [h for h in s.running if h.cpus < h.workers and h.hungry]
    for h in sorted(short, key=lambda h: -left[h.job.id] / h.cpus):
        if not free:
            break
        out.append(("grow", h.job.id, claim(h.workers - h.cpus)))
    blocked = False
    started = set()
    ending = widen and any(h.job.short for h in s.running)

    def width_of(j: Job) -> int:
        return s.per_core * max(1, math.ceil(cores * cost(j) / work - 1e-9))

    def alone(j: Job) -> float:
        """The longest case, where it outlasts all the job's work on its width: it is the job's length."""
        case = j.longest or 0.0
        return case if widen and case > cost(j) / width_of(j) else 0.0

    for jobs, pending in ((first, 0.0), (rest, s.pending)):
        if len(started) < len(first) and jobs is rest:
            break
        # A width planned to end the work in under a minute is startup, not speed: tiny jobs get a core.
        work = max(cores * 60.0, pending + sum(cost(j) for j in jobs) + sum(left.values()))
        # The short ones cheapest first: what they find is known soonest.
        for j in sorted(jobs, key=cost if jobs is first else lambda j: (-alone(j), -cost(j))):
            width = width_of(j)
            # A short one starts on what there is: it ends before a wait for its width would. So does
            # a long one as the short ones end, a few cpus at a time: it takes the next ones.
            half = s.per_core * math.ceil(width / 2 / s.per_core)
            enough = s.per_core if jobs is first or ending else width if blocked else half
            if sum(map(len, free)) < enough:
                blocked = True
                continue
            got = claim(width)
            out.append(("start", j.id, got, width))
            started.add(j.id)
    if not widen or s.pending or len(started) < len(s.queued):
        return out
    # One whose cases follow its cpus before one that has not said so.
    wide = [h for h in s.running if h.job.longest is not None and h.hungry]
    wide = wide or [h for h in s.running if h.hungry]
    wide = wide or [h for h in s.running if h.job.id not in kept] or list(s.running)
    cpus = {h.job.id: h.cpus + sum(len(o[2]) for o in out if o[:2] == ("grow", h.job.id)) for h in wide}
    while wide and free:
        i = min(cpus, key=lambda i: (-left[i] / cpus[i], cpus[i]))
        got = claim(1)
        cpus[i] += len(got)
        out.append(("grow", i, got))
    return out


def fixed_plan(s: State) -> list[tuple]:
    """The hand-out before decision 16347, the replay's baseline: no job runs wider than its start
    planned, and the costliest starts first."""
    return plan(s, widen=False)


def parse(lines) -> State:
    mask = per_core = 0
    free: tuple = ()
    pending = 0.0
    queued, running = [], []
    for line in lines:
        f = line.split()
        if not f:
            continue
        kind, args = f[0], f[1:]
        if kind == "mask":
            mask, per_core = int(args[0]), int(args[1])
        elif kind == "free":
            free = tuple(tuple(int(c) for c in core.split(",")) for core in args)
        elif kind == "pending":
            pending = float(args[0])
        elif kind in ("queue", "run"):
            job = Job(args[0], *(None if a == "-" else float(a) for a in args[1:3]))
            if kind == "queue":
                queued.append(job)
            else:
                cores = tuple(tuple(int(c) for c in core.split(",")) for core in args[3].split("/"))
                use = None if args[6] == "-" else float(args[6])
                running.append(Held(job, cores, int(args[4]), float(args[5]), use))
        else:
            raise SystemExit(f"land_sched: unknown line {line!r}")
    return State(mask, per_core, free, pending, tuple(queued), tuple(running))


def simulate(policy, jobs, mask: int, holds=(), most={}):
    """`jobs` (job, the CPU-s it takes) all queued at 0 on `mask` cpus (two to a core), of which
    other steps hold some at first, `holds` (cpus, until), the first ones first. A job runs at
    min(its cpus, its workers, CPU-s over its longest case, `most`) cpus' worth, past its workers when its
    longest case is known, and is looked at every half a minute, as `watch` does. Returns the makespan, the cpu-seconds free while a job was queued, and
    the cpu-seconds free or held idle in all."""
    cost = {j.id: c for j, c in jobs}
    job = {j.id: j for j, _ in jobs}
    rate_cap = {j.id: min(most.get(j.id, math.inf), c / j.longest if j.longest else math.inf) for j, c in jobs}
    held = sum(n for n, _ in holds)
    free, blocks, at = list(range(held, mask)), [], 0
    for n, until in holds:
        blocks.append((until, list(range(at, at + n))))
        at += n
    queue = list(job)
    run: dict[str, list] = {}  # id -> [cpus, workers, work left, CPU-s spent, cpus used]
    cores = lambda cpus: tuple((c, c + 1) if c + 1 in cpus else (c,) for c in cpus if c % 2 == 0 or c - 1 not in cpus)
    t = wait = 0.0
    while queue or run:
        s = State(
            mask,
            2,
            cores(free),
            0.0,
            tuple(job[j] for j in queue),
            tuple(Held(job[j], cores(r[0]), r[1], r[3], r[4]) for j, r in run.items()),
        )
        for kind, j, cpus, *w in policy(s):
            if kind == "take":
                run[j][0] = [c for c in run[j][0] if c not in cpus]
                free = sorted(free + list(cpus))
                continue
            free = [c for c in free if c not in cpus]
            if kind == "start":
                queue.remove(j)
                run[j] = [list(cpus), w[0], cost[j], 0.0, None]
            else:
                run[j][0] = sorted(run[j][0] + list(cpus))
        rate = {
            j: min(len(r[0]), r[1] if job[j].longest is None else math.inf, rate_cap[j]) for j, r in run.items()
        }
        ends = [(t + r[2] / rate[j], j) for j, r in run.items()]
        ends += [(until, "") for until, _ in blocks[:1]] + [(t + TICK, None)]
        end, who = min(ends, key=lambda e: e[0])
        for j, r in run.items():
            r[2] -= rate[j] * (end - t)
            r[3] += rate[j] * (end - t)
            if who is None:
                r[4] = rate[j]
        if queue:
            wait += len(free) * (end - t)
        t = end
        if who == "":
            free = sorted(free + blocks.pop(0)[1])
        elif who is not None:
            free = sorted(free + run.pop(who)[0])
    return t, wait, mask * t - sum(n * min(t, u) for n, u in holds) - sum(cost.values())


def bound(total: float, longest: float, mask: int, holds=()) -> float:
    """The makespan were no cpu idle (held ones counted from when they are freed), plus the
    longest case, which no width shortens."""
    t = done = 0.0
    cpus = mask - sum(n for n, _ in holds)
    for n, until in sorted(holds, key=lambda h: h[1]) + [(0, math.inf)]:
        if done + cpus * (until - t) >= total:
            return t + (total - done) / cpus + longest
        done += cpus * (until - t)
        t, cpus = until, cpus + n
    raise AssertionError("unreachable")


# Where the binaries are replayed: all cpus free; and as at a landing, the native differential
# and the matrices, started before the binaries were built, holding a third a few minutes more.
SCENARIOS = (
    (12, (), "12 cpus"),
    (24, (), "24 cpus"),
    (32, (), "32 cpus"),
    (24, ((8, 300.0),), "24 cpus, 8 held by other steps until 300 s"),
)


def watch(seconds: float, jobs: dict[str, int], every: float = 3.0):
    """Of each job, by its first process: (the CPU-s its processes spent, the cpus it used)."""
    tick = os.sysconf("SC_CLK_TCK")

    def look():
        kids, spent = {}, {}
        for d in filter(str.isdigit, os.listdir("/proc")):
            try:
                with open(f"/proc/{d}/stat") as f:
                    stat = f.read().rsplit(")", 1)[1].split()
            except OSError:
                continue
            kids.setdefault(int(stat[1]), []).append(int(d))
            # Its own, and its children's that have ended.
            spent[int(d)] = sum(map(int, stat[11:15])) / tick
        out = {}
        for job, pid in jobs.items():
            total, ready, todo = 0.0, 0, [pid]
            while todo:
                p = todo.pop()
                todo += kids.get(p, [])
                total += spent.get(p, 0.0)
                try:
                    for t in os.listdir(f"/proc/{p}/task"):
                        with open(f"/proc/{p}/task/{t}/stat") as f:
                            ready += f.read().rsplit(")", 1)[1].split()[0] == "R"
                except OSError:
                    continue
            out[job] = total, ready
        return out

    began, first = time.monotonic(), look()
    looks = [last := first]
    while time.monotonic() - began < seconds:
        time.sleep(min(every, seconds))
        looks.append(last := look())
    for job in jobs:
        ran = (last[job][0] - first[job][0]) / (time.monotonic() - began)
        ready = sum(l[job][1] for l in looks) / len(looks)
        yield job, max(l[job][0] for l in looks), max(ran, ready)


def replay(lines) -> int:
    jobs, most = [], {}
    for line in lines:
        f = line.split()
        if f:
            longest = None if f[2:3] in ([], ["-"]) else float(f[2])
            jobs.append((Job(f[0], float(f[1]), longest), float(f[3] if len(f) > 3 else f[1])))
            if len(f) > 4:
                most[f[0]] = float(f[4])
    total = sum(c for _, c in jobs)
    longest = max(max(j.longest or 0.0, c / most.get(j.id, math.inf)) for j, c in jobs)
    ok = True
    print(f"replay: {len(jobs)} jobs, {total:,.0f} CPU-s, longest case {longest:,.0f} s")
    for mask, holds, where in SCENARIOS:
        b = bound(total, longest, mask, holds)
        for name, policy in (("fixed", fixed_plan), ("widened", plan)):
            t, wait, idle = simulate(policy, jobs, mask, holds, most)
            print(
                f"replay: {where}: {name} {t:,.0f} s ({t / b:.2f} of the bound {b:,.0f} s), "
                f"{wait:,.0f} cpu-s free while a job waited, {idle:,.0f} idle in all"
            )
        if t > 1.15 * b or wait > 0.01 * total:
            print(f"replay: FAILED on {where}: the new hand-out misses 1.15 times its bound or idles")
            ok = False
    return 0 if ok else 1


def main(argv) -> int:
    if argv == ["plan"]:
        for kind, j, cpus, *w in plan(parse(sys.stdin)):
            print(kind, j, ",".join(map(str, cpus)), *w)
        return 0
    if argv[:1] == ["watch"] and len(argv) > 1:
        for job, spent, use in watch(float(argv[1]), {j: int(p) for j, p in (a.rsplit("=", 1) for a in argv[2:])}):
            print(job, f"{spent:.0f} {use:.1f}")
        return 0
    if argv == ["replay"]:
        return replay(sys.stdin)
    if argv == ["short"]:
        print(int(SHORT), *EARLY)
        return 0
    print("usage: land_sched.py plan|replay <state or jobs on standard input>, watch <s> <id>=<pid>..., or short", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
