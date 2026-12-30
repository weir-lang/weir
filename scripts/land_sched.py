#!/usr/bin/env python3
"""`just land`'s cpu hand-out (decisions 12350, 16347): which queued job starts on which cpus, and
which running one takes freed ones, as a pure function over plain data.

`plan` reads the state on standard input, one fact a line, and prints what to do:

    mask <cpus> <cpus per core>       the caller's affinity mask
    free <cpu,cpu> <cpu,cpu> ...      the free cpus, a core's together, in the mask's order
    pending <CPU-s>                   work recorded for jobs not queued yet (unbuilt binaries)
    queue <id> <CPU-s|-> <longest case, s|-> grow|fixed     a queued job, in the order queued
    run <id> <CPU-s|-> <longest|-> grow|fixed <cpus held> <workers> <CPU-s held so far>

    start <id> <cpu,cpu,...> <workers>
    grow <id> <cpu,cpu,...>

What a job spent and its longest case are the last landing's (CPU-s `-` when unknown: taken as the
costliest known). A `grow` job runs a case on each cpu it holds and takes freed ones, first up to
the width it was started for (`workers`), then, once nothing is queued, past it. A longest case is
known of a job whose cases go through `par_map` (tests/common/) or scripts/matrices.py, which look
at their cpus between cases; what else a binary runs, it runs on `workers` threads.

`replay` reads `<job> <recorded CPU-s> [<its longest case, s>|- [<CPU-s it takes>]]` lines and
prints, for widths fixed at the start and for this hand-out, the makespan and idle cpu-seconds of
those jobs on 12, 24 and 32 cpus and on 24 of which other steps hold 8 for the first 300 s; it
exits 1 when this one misses its bound. `short` prints the CPU-s up to which a suite is a short one.
"""

import math
import sys
from dataclasses import dataclass


# What a suite spent and is yet a short one, in CPU-seconds: 28 of 41 test binaries, 3 % of the work,
# most of what a change breaks. They run before any long one starts, so the cheap failures of a
# landing are known in its first minutes.
SHORT = 650.0


@dataclass(frozen=True)
class Job:
    id: str
    cost: float | None
    longest: float | None
    grows: bool

    @property
    def short(self) -> bool:
        return self.id.startswith("t:") and self.cost is not None and self.cost <= SHORT


@dataclass(frozen=True)
class Held:
    job: Job
    cpus: int
    workers: int
    used: float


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
    until the job ends."""
    jobs = [j for j in s.queued] + [h.job for h in s.running]
    unknown = max((j.cost for j in jobs if j.cost is not None), default=1.0)

    def cost(j: Job) -> float:
        return unknown if j.cost is None else j.cost

    left = {h.job.id: max(0.0, cost(h.job) - h.used) for h in s.running}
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

    short = [h for h in s.running if h.job.grows and h.cpus < h.workers]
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
            enough = s.per_core if jobs is first or ending and j.grows else width if blocked else half
            if sum(map(len, free)) < enough:
                blocked = True
                continue
            got = claim(width)
            out.append(("start", j.id, got, width if j.grows else len(got)))
            started.add(j.id)
    if not widen or s.pending or len(started) < len(s.queued):
        return out
    # One whose cases follow its cpus before one that has not said so.
    wide = [h for h in s.running if h.job.grows and h.job.longest is not None] or [h for h in s.running if h.job.grows]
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
            job = Job(args[0], *(None if a == "-" else float(a) for a in args[1:3]), args[3] == "grow")
            if kind == "queue":
                queued.append(job)
            else:
                running.append(Held(job, int(args[4]), int(args[5]), float(args[6])))
        else:
            raise SystemExit(f"land_sched: unknown line {line!r}")
    return State(mask, per_core, free, pending, tuple(queued), tuple(running))


def simulate(policy, jobs, mask: int, holds=()):
    """`jobs` (job, the CPU-s it takes) all queued at 0 on `mask` cpus (two to a core), of which
    other steps hold some at first, `holds` (cpus, until), the first ones first. A job runs at
    min(its cpus, its workers, CPU-s over its longest case) cpus' worth, past its workers when its
    longest case is known. Returns the makespan, the cpu-seconds free while a job was queued, and
    the cpu-seconds free or held idle in all."""
    cost = {j.id: c for j, c in jobs}
    job = {j.id: j for j, _ in jobs}
    rate_cap = {j.id: (c / j.longest if j.longest else math.inf) for j, c in jobs}
    held = sum(n for n, _ in holds)
    free, blocks, at = list(range(held, mask)), [], 0
    for n, until in holds:
        blocks.append((until, list(range(at, at + n))))
        at += n
    queue = list(job)
    run: dict[str, list] = {}  # id -> [cpus, workers, work left, cpu-s held]
    t = wait = 0.0
    while queue or run:
        s = State(
            mask,
            2,
            tuple((c, c + 1) if c + 1 in free else (c,) for c in free if c % 2 == 0 or c - 1 not in free),
            0.0,
            tuple(job[j] for j in queue),
            tuple(Held(job[j], len(r[0]), r[1], r[3]) for j, r in run.items()),
        )
        for kind, j, cpus, *w in policy(s):
            free = [c for c in free if c not in cpus]
            if kind == "start":
                queue.remove(j)
                run[j] = [list(cpus), w[0], cost[j], 0.0]
            else:
                run[j][0] += cpus
        rate = {
            j: min(len(r[0]), r[1] if job[j].longest is None else math.inf, rate_cap[j]) for j, r in run.items()
        }
        ends = [(t + r[2] / rate[j], j) for j, r in run.items()]
        ends += [(until, None) for until, _ in blocks[:1]]
        end, who = min(ends)
        for j, r in run.items():
            r[2] -= rate[j] * (end - t)
            r[3] += len(r[0]) * (end - t)
        if queue:
            wait += len(free) * (end - t)
        t = end
        if who is None:
            free = sorted(free + blocks.pop(0)[1])
        else:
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


def replay(lines) -> int:
    jobs = []
    for line in lines:
        f = line.split()
        if f:
            longest = None if f[2:3] in ([], ["-"]) else float(f[2])
            jobs.append((Job(f[0], float(f[1]), longest, True), float(f[3] if len(f) > 3 else f[1])))
    total = sum(c for _, c in jobs)
    longest = max(j.longest or 0.0 for j, _ in jobs)
    ok = True
    print(f"replay: {len(jobs)} jobs, {total:,.0f} CPU-s, longest case {longest:,.0f} s")
    for mask, holds, where in SCENARIOS:
        b = bound(total, longest, mask, holds)
        for name, policy in (("fixed", fixed_plan), ("widened", plan)):
            t, wait, idle = simulate(policy, jobs, mask, holds)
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
    if argv == ["replay"]:
        return replay(sys.stdin)
    if argv == ["short"]:
        print(int(SHORT))
        return 0
    print("usage: land_sched.py plan|replay <state or jobs on standard input>, or short", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
