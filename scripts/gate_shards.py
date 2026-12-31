#!/usr/bin/env python3
"""What a run of .github/workflows/gate.yml tests, and on which runner (docs/process.md §8).

The binaries are those `just land` runs: cargo's, but for the sweeps scripts/land_dispatch.sh names in
`later`, and the justfile's `selfhost_suites`. Both lists are read where they stand.

  gate_shards.py plan <shards>                   the matrix, as JSON: a name and its suites each
  gate_shards.py run <suite>[:<i>/<n>]…          runs them on the built tree, each one after another
                                                 whatever failed before it, and exits 1 if any did
"""

import json
import pathlib
import re
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
# What each spent at a landing, in CPU-seconds; one that is not here counts as SHORT.
COSTS = ROOT / "scripts/gate_costs.txt"
SHORT = 60.0
# The suites longer than a runner's share, cut by case.
CUT = {"native": 5, "selfhost_programs": 2}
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
    return jobs + [{"name": f"{s} {i + 1} of {n}", "suites": f"{s}:{i}/{n}"} for s, n in CUT.items() for i in range(n)]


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


def run(args: list[str]) -> int:
    failed = []
    for arg in args:
        suite, _, part = arg.partition(":")
        command = [*CARGO, "--no-fail-fast", *target(suite)]
        if part:
            i, n = map(int, part.split("/"))
            command += ["--", "--exact", *cases(suite, i, n)]
        print(f"::group::{arg}", flush=True)
        began = time.monotonic()
        status = subprocess.run(command, cwd=ROOT).returncode
        print("::endgroup::", flush=True)
        print(f"{arg}: exit {status}, {time.monotonic() - began:.0f} s", flush=True)
        if status != 0:
            failed.append(arg)
            print(f"::error::{arg} failed", flush=True)
    return 1 if failed else 0


def main(argv: list[str]) -> int:
    match argv:
        case ["plan", shards]:
            print(json.dumps(plan(int(shards))))
            return 0
        case ["run", *args] if args:
            return run(args)
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
