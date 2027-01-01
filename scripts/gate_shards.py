#!/usr/bin/env python3
"""What a run of .github/workflows/gate.yml tests, and on which runner (docs/process.md §8).

The binaries are those `just land` runs: cargo's, but for the sweeps scripts/land_dispatch.sh names in
`later`, and the justfile's `selfhost_suites`. Both lists are read where they stand. With them the
gate in Weir (selfhost/gate.weir), as `just by=self quick` has it, in two of its parts.

  gate_shards.py plan <shards>                   the matrix, as JSON: a name and its suites each
  gate_shards.py run <suite>[:<i>/<n>]…          runs them on the built tree, each one after another,
                                                 `in-weir:<part>+<part>` being parts of the gate in Weir,
                                                 whatever failed before it, and exits 1 if any did
  gate_shards.py said <run id | gate/<name>>     what a run on GitHub found: its commit, then each red
                                                 job with the first case that failed; exits 1 unless
                                                 all are green, 3 while it runs
"""

import json
import os
import pathlib
import re
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
# What each spent at a landing, in CPU-seconds; one that is not here counts as SHORT.
COSTS = ROOT / "scripts/gate_costs.txt"
SHORT = 60.0
LIBRARIES = ("/usr/lib64", "/usr/lib/x86_64-linux-gnu", "/usr/lib")
# The suites longer than a runner's share, cut by case.
CUT = {"native": 5, "selfhost_programs": 2}
# Of these a landing judges every twentieth case (tests/common/selfhost.rs `sample`); this judges every
# tenth, which holds the landing's and as many again.
SAMPLED = {"selfhost_native", "selfhost_run", "selfhost_tool"}
# The parts of the gate in Weir, a runner each: `std` is as long as the rest. `native` is the suites'.
IN_WEIR = {
    "the gate in Weir, std": ["std"],
    "the gate in Weir, the rest": [
        "corpus", "surface", "oracle", "fixes", "examples", "fmt", "printed", "spec", "cases", "lsp",
    ],
}
CARGO = ["cargo", "test", "--locked", "--profile", "gate"]


def listed(path: str, pattern: str) -> list[str]:
    found = re.search(pattern, (ROOT / path).read_text(), re.M)
    if found is None:
        raise SystemExit(f"gate_shards: {path} holds no line {pattern!r}")
    return found[1].split()


def suites() -> list[str]:
    said = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1"], cwd=ROOT, check=True, capture_output=True
    ).stdout
    later = set(listed("scripts/land_dispatch.sh", r'^later="([^"]*)"'))
    # One that moves a module of std runs it (decision 16407); a gate runs it always.
    later.discard("std_demand")
    targets = [t for p in json.loads(said)["packages"] if p["name"] == "weir" for t in p["targets"]]
    names = ["lib", "bin-weir"]
    names += [t["name"] for t in targets if "test" in t["kind"] and t["test"] and t["name"] not in later]
    return names + listed("justfile", r'^selfhost_suites := "([^"]*)"')


def plan(shards: int) -> list[dict]:
    costs = {k: float(v) for k, v in (l.split() for l in COSTS.read_text().splitlines() if l)}
    rest = sorted((s for s in suites() if s not in CUT), key=lambda s: -costs.get(s, SHORT))
    held: list[tuple[float, list[str]]] = [(0.0, []) for _ in range(shards)]
    for s in rest:
        at = min(range(shards), key=lambda i: held[i][0])
        held[at] = (held[at][0] + costs.get(s, SHORT), [*held[at][1], s])
    jobs = [
        {"name": names[0] + (f" and {len(names) - 1} more" if names[1:] else ""), "suites": " ".join(names)}
        for _, names in held
        if names
    ]
    jobs += [{"name": f"{s} {i + 1} of {n}", "suites": f"{s}:{i}/{n}"} for s, n in CUT.items() for i in range(n)]
    return jobs + [{"name": name, "suites": "in-weir:" + "+".join(parts)} for name, parts in IN_WEIR.items()]


def target(suite: str) -> list[str]:
    if suite == "lib":
        return ["--lib"]
    return ["--bin", "weir"] if suite == "bin-weir" else ["--test", suite]


def cases(suite: str, i: int, n: int) -> list[str]:
    said = subprocess.run([*CARGO, *target(suite), "--", "--list"], cwd=ROOT, check=True, capture_output=True, text=True)
    names = [l.removesuffix(": test") for l in said.stdout.splitlines() if l.endswith(": test")]
    if not names:
        raise SystemExit(f"gate_shards: {suite} lists no case")
    return names[i::n]


def in_weir(parts: list[str]) -> int:
    """The gate in Weir over `parts`, compiled by the compiler in Weir that the suites ran by, its
    command lines answered by the `weir` beside it (tests/common/selfhost.rs)."""
    made = max((ROOT / "target/tmp").glob("selfhost-*/weir"), key=lambda p: p.stat().st_mtime).parent
    libraries = [next(filter(os.path.exists, (f"{d}/{l}" for d in LIBRARIES))) for l in ("libc.so.6", "libm.so.6")]
    gate = made / "gate"
    built = subprocess.run(
        [made / "asm", "-O", "selfhost/gate.weir", made / "rt.o", made / "rt_dev.o", *libraries, "-o", gate], cwd=ROOT
    )
    if built.returncode != 0:
        return built.returncode
    only = [a for p in parts for a in ("--only", p)]
    env = os.environ | {"WEIR_ROOT": str(ROOT)}
    return subprocess.run([gate, *only, "--weir", made / "weir"], cwd=ROOT, env=env).returncode


def run(args: list[str]) -> int:
    failed = []
    for arg in args:
        suite, _, part = arg.partition(":")
        print(f"::group::{arg}", flush=True)
        began = time.monotonic()
        if suite == "in-weir":
            status = in_weir(part.split("+"))
        else:
            command = [*CARGO, "--no-fail-fast", *target(suite)]
            if part:
                i, n = map(int, part.split("/"))
                command += ["--", "--exact", *cases(suite, i, n)]
            env = os.environ | ({"WEIR_SELFHOST_STEP": "10"} if suite in SAMPLED else {})
            status = subprocess.run(command, cwd=ROOT, env=env).returncode
        print("::endgroup::", flush=True)
        print(f"{arg}: exit {status}, {time.monotonic() - began:.0f} s", flush=True)
        if status != 0:
            failed.append(arg)
            print(f"::error::{arg} failed", flush=True)
    return 1 if failed else 0


def gh(*args: str) -> str:
    return subprocess.run(["gh", *args], cwd=ROOT, check=True, capture_output=True, text=True).stdout


# A case that failed, as libtest and as tests/common `run_cases` print it, and what else ends a job.
FAILED = re.compile(r"^(?:test (.+) \.\.\. FAILED|FAIL (\S.*)|(error(?:\[\w+\])?: .+)|##\[error\](.+))$")


def first_failure(job: int) -> str:
    log = gh("api", "--allow-escape-sequences", f"repos/{{owner}}/{{repo}}/actions/jobs/{job}/logs")
    lines = (re.sub(r"^\S+Z ", "", l) for l in log.splitlines())
    found = [next(filter(None, m.groups())) for m in map(FAILED.match, lines) if m]
    return found[0] if found else "no line of its log names a failure"


def said(run: str) -> int:
    if not run.isdigit():
        runs = json.loads(gh("run", "list", "--branch", run, "--workflow", "gate.yml", "--limit", "1", "--json", "databaseId"))
        if not runs:
            raise SystemExit(f"gate_shards: no run of the branch {run}")
        run = str(runs[0]["databaseId"])
    r = json.loads(gh("run", "view", run, "--json", "headSha,headBranch,status,jobs"))
    jobs = r["jobs"]
    red = [j for j in jobs if j["conclusion"] in ("failure", "timed_out", "cancelled")]
    green = sum(j["conclusion"] == "success" for j in jobs)
    for j in red:
        why = first_failure(j["databaseId"]) if j["conclusion"] == "failure" else j["conclusion"]
        print(f"{j['name']}: {why}")
    left = f", {len(jobs) - green - len(red)} still to end" if r["status"] != "completed" else ""
    print(f"{r['headBranch']} {r['headSha']}: {green} of {len(jobs)} jobs green, {len(red)} red{left} (run {run})")
    if r["status"] != "completed":
        return 3
    return 0 if green == len(jobs) else 1


def main(argv: list[str]) -> int:
    match argv:
        case ["plan", shards]:
            print(json.dumps(plan(int(shards))))
            return 0
        case ["run", *args] if args:
            return run(args)
        case ["said", which]:
            return said(which)
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
