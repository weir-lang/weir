#!/usr/bin/env python3
"""`just land`'s cpu hand-out (decision 12350): which queued job starts on which cpus, and which
running test binary takes freed ones, as a pure function over plain data.

`plan` reads the state on standard input, one fact a line, and prints what to do:

    mask <cpus> <cpus per core>       the caller's affinity mask
    free <cpu,cpu> <cpu,cpu> ...      the free cpus, a core's together, in the mask's order
    pending <CPU-s>                   work recorded for jobs not queued yet (unbuilt binaries)
    queue <id> <CPU-s|-> grow|fixed   a queued job, in the order it was queued
    run <id> <CPU-s|-> grow|fixed <cpus held> <workers> <CPU-s held so far>

    start <id> <cpu,cpu,...> <workers>
    grow <id> <cpu,cpu,...>

A job's CPU-s is what it spent at the last landing (`-` when unknown: taken as the costliest
known). A `grow` job (a test binary) runs `workers` workers and takes cpus up to that many.

`replay` reads `<job> <CPU-s> [<its longest case, s>]` lines and prints, for the hand-out before
this one and this one, the makespan and idle cpu-seconds of those jobs on 12 and 24 cpus and on 24
of which the mutation pass holds 12 until it ends; it exits 1 when this one misses its bound.
"""

import math
import sys
from dataclasses import dataclass


@dataclass(frozen=True)
class Job:
    id: str
    cost: float | None
    grows: bool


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


def plan(s: State) -> list[tuple]:
    """Each job's width is its share of the mask in proportion to its CPU-s among all the work
    left, whole cores up: jobs started together end together, and a job started while the
    mutation pass holds half its width takes the pass's cpus once they are freed. Running test
    binaries short of their width are topped up first (the most work left a cpu first); then queued
    jobs start, costliest first, each once half its width is free, and behind one that cannot,
    only on its whole width, so no cpu idles while a job waits and none runs two workers for
    long."""
    jobs = [j for j in s.queued] + [h.job for h in s.running]
    unknown = max((j.cost for j in jobs if j.cost is not None), default=1.0)

    def cost(j: Job) -> float:
        return unknown if j.cost is None else j.cost

    left = {h.job.id: max(0.0, cost(h.job) - h.used) for h in s.running}
    cores = s.mask // s.per_core
    # A width planned to end the work in under a minute is startup, not speed: tiny jobs get a core.
    work = max(cores * 60.0, s.pending + sum(cost(j) for j in s.queued) + sum(left.values()))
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
    for j in sorted(s.queued, key=lambda j: -cost(j)):
        width = s.per_core * max(1, math.ceil(cores * cost(j) / work - 1e-9))
        if sum(map(len, free)) < (width if blocked else s.per_core * math.ceil(width / 2 / s.per_core)):
            blocked = True
            continue
        got = claim(width)
        out.append(("start", j.id, got, width if j.grows else len(got)))
    return out


def old_plan(s: State) -> list[tuple]:
    """The hand-out before decision 12350, the replay's baseline: queued jobs costliest first,
    each on its share of the cpus free now in proportion to its CPU-s among the queued jobs'
    (half of them when unknown), at least two, while two are free or nothing else holds any."""
    free = [c for core in s.free for c in core]
    holding = len(s.running)
    queue = sorted(s.queued, key=lambda j: -(j.cost if j.cost is not None else 1e18))
    out = []
    while queue and free:
        if len(free) < 2 and holding:
            break
        j = queue.pop(0)
        if j.cost is None:
            w = (len(free) + 1) // 2
        else:
            total = sum(q.cost if q.cost is not None else j.cost for q in [j] + queue)
            w = math.ceil(len(free) * j.cost / total - 1e-9)
        w = min(max(w, 2), len(free))
        out.append(("start", j.id, tuple(free[:w]), w))
        free = free[w:]
        holding += 1
    return out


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
            job = Job(args[0], None if args[1] == "-" else float(args[1]), args[2] == "grow")
            if kind == "queue":
                queued.append(job)
            else:
                running.append(Held(job, int(args[3]), int(args[4]), float(args[5])))
        else:
            raise SystemExit(f"land_sched: unknown line {line!r}")
    return State(mask, per_core, free, pending, tuple(queued), tuple(running))


def simulate(policy, jobs, mask: int, holds=()):
    """`jobs` (id, CPU-s, longest case) all queued at 0 on `mask` cpus (two to a core), of which
    other steps hold some at first, `holds` (cpus, until), the first ones first. A job runs at
    min(its cpus, its workers, CPU-s over its longest case) cpus' worth. Returns the makespan, the
    cpu-seconds free while a job was queued, and the cpu-seconds free or held idle in all."""
    cost = {j: c for j, c, _ in jobs}
    rate_cap = {j: (c / l if l else math.inf) for j, c, l in jobs}
    held = sum(n for n, _ in holds)
    free, blocks, at = list(range(held, mask)), [], 0
    for n, until in holds:
        blocks.append((until, list(range(at, at + n))))
        at += n
    queue = [j for j, _, _ in jobs]
    run: dict[str, list] = {}  # id -> [cpus, workers, work left, cpu-s held]
    t = wait = 0.0
    while queue or run:
        s = State(
            mask,
            2,
            tuple((c, c + 1) if c + 1 in free else (c,) for c in free if c % 2 == 0 or c - 1 not in free),
            0.0,
            tuple(Job(j, cost[j], True) for j in queue),
            tuple(Held(Job(j, cost[j], True), len(r[0]), r[1], r[3]) for j, r in run.items()),
        )
        for kind, j, cpus, *w in policy(s):
            free = [c for c in free if c not in cpus]
            if kind == "start":
                queue.remove(j)
                run[j] = [list(cpus), w[0], cost[j], 0.0]
            else:
                run[j][0] += cpus
        rate = {j: min(len(r[0]), r[1], rate_cap[j]) for j, r in run.items()}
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


# Where the binaries are replayed: all cpus free; and as at a landing, the mutation pass holding
# half until it ends while the native differential and the matrices, started before the
# binaries were built, hold most of the rest a few minutes more.
SCENARIOS = (
    (12, (), "12 cpus"),
    (24, (), "24 cpus"),
    (24, ((8, 300.0), (12, 1500.0)), "24 cpus, 12 held by the pass until 1,500 s, 8 by other steps until 300 s"),
    (24, ((8, 300.0), (12, math.inf)), "24 cpus, 12 held by the pass throughout, 8 by other steps until 300 s"),
)


def replay(lines) -> int:
    jobs = []
    for line in lines:
        f = line.split()
        if f:
            jobs.append((f[0], float(f[1]), float(f[2]) if len(f) > 2 else 0.0))
    total = sum(c for _, c, _ in jobs)
    longest = max(l for _, _, l in jobs)
    ok = True
    print(f"replay: {len(jobs)} jobs, {total:,.0f} CPU-s, longest case {longest:,.0f} s")
    for mask, holds, where in SCENARIOS:
        b = bound(total, longest, mask, holds)
        for name, policy in (("old", old_plan), ("new", plan)):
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
    print("usage: land_sched.py plan|replay <state or jobs on standard input>", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
