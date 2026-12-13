#!/usr/bin/env python3
"""Kernel W's reach over programs users write (docs/research/kernel-reach-real.md).

    scripts/kernel_census.py run <weir> <out.json> <set> [files…]
    scripts/kernel_census.py report <out.json> [--instances] [--own | --std-opaque]
    scripts/kernel_census.py reach <weir> [<out.json>]

`run` runs `<weir> kernel --coverage` and `<weir> kernel` on every file of a set and writes what
they print, parsed, to `out.json`. The sets:
  real    examples/**/*.weir, tests/std/*.weir, bench/**/*.weir, wgrep/*.weir (the programs users write)
  std     std/*.weir, each read as a program of its own
  corpus  tests/corpus/{accept,reject}/*.w
  files   the files named after the set

`report` prints, from `out.json`: the functions and programs inside; per construct class the
functions and programs it alone keeps out and those it keeps out with others; and the unlock
curve: classes admitted greedily, each step the class that frees the most functions (ties, and
steps that free none, by the most functions still blocked it blocks), with the functions and the
programs inside after each. `--instances` first admits the classes a monomorphised export would
not meet (`GENERIC`: each generic item seen as its instances, as `weir build` sees it). `--own`
counts only what each function's own declaration holds, as if every item it names were inside;
`--std-opaque` leaves out what std's items (`<std>/…`) hold, as if each were a trusted signature.

`reach` is the standing metric (`scripts/metrics.py --kernel-reach`, docs/metrics.md): `run` over
the `real` set (written to `out.json` if named), then one line of the functions and programs
inside, in the closure view and in the whole-program view (in a program `weir kernel` exports).

A function is inside when its declaration and every item it names, transitively, hold no
construct outside the fragment and the program holds none in no item (`weir kernel --coverage`);
every function of a program `weir kernel` exports is. A program (a file with `main` among its
own functions) is inside, `main`-cut, when `main` is: the export cut to what `main` reaches; and
whole when `weir kernel` exits 0. Functions are counted once by (file, line, name): a module
several programs load counts once, by the first program that loads it.
"""

import concurrent.futures
import json
import os
import re
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

FN = re.compile(r"^fn (\S+) \(([^()]*)\): (inside|outside)$")
VIA = re.compile(r"^  via (\w+) `(.*?)` \(([^()]*)\): (.*) \(([^()]*)\)$")
PROG = re.compile(r"^  program: (.*)$")
OWN = re.compile(r"^  (.*) \(([^()]*)\)$")

# Each `what` `src/kernel/` writes, folded to the construct a proof would admit.
CLASSES = [
    (r"^`[iu](8|16|32|64|size)` (type|literal)$|^fixed-width integer literal$", "fixed-width integers"),
    (r"^`f(32|64)` type$|^float literal$", "floats"),
    (r"^`char` type$|^character literal$", "`char`"),
    (r"^`Bytes` type$|^byte string literal$", "`Bytes`"),
    (r"^prelude enum `.*`$", "prelude enum"),
    (r"^prelude struct `.*`$", "prelude struct"),
    (r"^prelude effect `.*`$", "prelude effect (`Io`, `Spawn`, …)"),
    (r"^prelude handler `.*`$", "prelude handler"),
    (r"^binder `.*` spelled like a variant$", "binder spelled like a variant"),
    (r"^binder `.*` spelled like a `const`$", "binder spelled like a `const`"),
    (r"^a repeated or built-in item name `.*`$", "repeated or built-in item name"),
    (r"^`const` `.*` without a value$", "`const` without a value"),
    (r"^`const` `.*` of type `.*`$", "`const` of a non-scalar type"),
    (r"^ground atom `.*` in a bound row$", "ground atom in a bound row"),
    (r"^wildcard `.*` in a bound row$", "wildcard in a bound row"),
    (r"^`(.*)\(\)`$", "builtin call"),
    (r"^`.*` arity$", "builtin arity"),
    (r"^`.*` with capabilities$", "builtin with capabilities"),
    (r"^`Mem` type$|^`Mem` or `Layout` in .*$|^borrow of `Mem` or `Layout` outside `resize`$", "`Mem`/`Layout` storage"),
    (r"^`Gen\[.*\]`$", "`Gen[home]`/`Gen[heap]`"),
    (r".* capability, whose `alloc` may not be `tail` \(R-FrameAlloc clause 13\)$", "refusing frame `alloc` (R-FrameAlloc 13)"),
    (r"^`.*` handler$", "foreign (`link`/`extern`) handler"),
    (r"^`.*` over a region capability$", "tracked/pool owner over a region capability"),
]
CLASSES = [(re.compile(p), c) for p, c in CLASSES]

# What a monomorphised export (each generic item replaced by its instances) would not meet: the
# generic declarations, type arguments and parameters, and the bounds of a type parameter.
GENERIC = {
    "generic `struct`",
    "generic `enum`",
    "generic `effect`",
    "generic `handler`",
    "generic capability parameter",
    "type argument",
    "type argument count",
    "type parameter or generic type",
    "type argument borrowing an unbranded tracked or pool owner",
    "`fix` type parameter",
    "`owned` bound",
    "`reflect` bound",
    "`canon` bound",
    "type parameter default",
    "`drops` naming no capability parameter",
    "`drops` naming an allocator capability",
}


def klass(what):
    for p, c in CLASSES:
        if p.search(what):
            return c
    return what


def files_of(kind, rest):
    if kind == "real":
        fs = sorted(ROOT.glob("examples/**/*.weir")) + sorted(ROOT.glob("tests/std/*.weir"))
        fs += sorted(ROOT.glob("bench/**/*.weir")) + sorted(ROOT.glob("wgrep/*.weir"))
        return [str(f.relative_to(ROOT)) for f in fs]
    if kind == "std":
        return [str(f.relative_to(ROOT)) for f in sorted(ROOT.glob("std/*.weir"))]
    if kind == "corpus":
        fs = sorted(ROOT.glob("tests/corpus/accept/*.w")) + sorted(ROOT.glob("tests/corpus/reject/*.w"))
        return [str(f.relative_to(ROOT)) for f in fs]
    if kind == "files":
        return rest
    sys.exit(f"unknown set {kind}")


def run_one(weir, f):
    exp = subprocess.run([weir, "kernel", f], cwd=ROOT, capture_output=True, text=True)
    first = exp.stderr.strip().splitlines()[:1]
    rec = {"file": f, "export": exp.returncode, "first": first[0] if first else ""}
    cov = subprocess.run([weir, "kernel", "--coverage", f], cwd=ROOT, capture_output=True, text=True)
    rec["coverage"] = cov.returncode
    fns = []
    for line in cov.stdout.splitlines():
        if m := FN.match(line):
            fns.append({"name": m[1], "at": m[2], "own": [], "via": [], "program": []})
        elif m := VIA.match(line):
            fns[-1]["via"].append({"kind": m[1], "item": m[2], "item_at": m[3], "what": m[4], "at": m[5]})
        elif m := PROG.match(line):
            fns[-1]["program"].append(m[1])
        elif m := OWN.match(line):
            fns[-1]["own"].append({"what": m[1], "at": m[2]})
    rec["fns"] = fns
    return rec


def run(weir, out, kind, rest):
    files = files_of(kind, rest)
    jobs = int(os.environ.get("CENSUS_JOBS", "4"))
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        recs = list(ex.map(lambda f: run_one(weir, f), files))
    data = {"set": kind, "programs": recs}
    if out:
        Path(out).write_text(json.dumps(data, indent=0))
    return data


def blockers(fn, view):
    own = {klass(o["what"]) for o in fn["own"]}
    if view == "own":
        return own
    via = [v for v in fn["via"] if view != "std-opaque" or not v["item_at"].startswith("<std>/")]
    return own | {klass(v["what"]) for v in via} | {klass(w) for w in fn["program"]}


def tally(progs, view):
    """Per function (by place and name) the classes keeping it out, every function of an exported
    program none; per program with `main`, `main`'s."""
    fns = {}
    prog_main = {}
    for p in progs:
        for fn in p.get("fns", []):
            key = (fn["at"], fn["name"])
            b = set() if p["export"] == 0 else blockers(fn, view)
            fns.setdefault(key, b)
            if fn["name"] == "main":
                prog_main[p["file"]] = b
    return fns, prog_main


def reach(weir, out):
    progs = run(weir, out, "real", [])["programs"]
    fns, prog_main = tally(progs, "closure")
    exported = {p["file"] for p in progs if p["export"] == 0}
    whole = {(fn["at"], fn["name"]) for p in progs if p["file"] in exported for fn in p.get("fns", [])}
    f_in = sum(not b for b in fns.values())
    p_in = sum(not b for b in prog_main.values())
    p_whole = sum(f in exported for f in prog_main)
    print(f"kernel reach (real, {len(progs)} files): closure {f_in} of {len(fns)} functions, "
          f"{p_in} of {len(prog_main)} programs; whole program {len(whole)} of {len(fns)} functions, "
          f"{p_whole} of {len(prog_main)} programs, {len(exported)} of {len(progs)} files exported")


def report(path, instances, view):
    data = json.loads(Path(path).read_text())
    progs = data["programs"]
    exported = sum(p["export"] == 0 for p in progs)
    failed = [p["file"] for p in progs if p["export"] != 0 and p.get("coverage", 0) != 0]
    fns, prog_main = tally(progs, view)
    admitted = set(GENERIC) if instances else set()
    print(f"set `{data['set']}`: {len(progs)} files, {exported} exported, "
          f"{len(failed)} not elaborated, {len(fns)} functions, "
          f"{len(prog_main)} programs with `main`\n")


    def left(b):
        return b - admitted

    n_in = sum(not left(b) for b in fns.values())
    p_in = sum(not left(b) for b in prog_main.values())
    print(f"inside ({view}{', generics as instances' if instances else ''}): {n_in} of {len(fns)} "
          f"functions, {p_in} of {len(prog_main)} programs (`main`-cut)\n")

    alone, withothers = Counter(), Counter()
    p_alone, p_with = Counter(), Counter()
    for b in fns.values():
        b = left(b)
        for c in b:
            (alone if len(b) == 1 else withothers)[c] += 1
    for b in prog_main.values():
        b = left(b)
        for c in b:
            (p_alone if len(b) == 1 else p_with)[c] += 1
    classes = sorted(set(alone) | set(withothers), key=lambda c: -(alone[c] + withothers[c]))
    print("| construct | fns it alone keeps out | fns it keeps out with others | programs alone | programs with others |")
    print("|---|---:|---:|---:|---:|")
    for c in classes:
        print(f"| {c} | {alone[c]} | {withothers[c]} | {p_alone[c]} | {p_with[c]} |")
    print()

    print("| step | admit | functions inside | programs inside (`main`-cut) |")
    print("|---:|---|---:|---:|")
    step = 0
    remaining = {k: left(b) for k, b in fns.items() if left(b)}
    premain = {k: left(b) for k, b in prog_main.items()}
    while remaining:
        count = Counter()
        frees = Counter()
        for b in remaining.values():
            for c in b:
                count[c] += 1
            if len(b) == 1:
                frees[next(iter(b))] += 1
        # Frees the most now; then the class most blocked functions need.
        best = max(count, key=lambda c: (frees[c], count[c], c))
        admitted.add(best)
        step += 1
        remaining = {k: b - {best} for k, b in remaining.items() if b - {best}}
        n_in = len(fns) - len(remaining)
        p_in = sum(not (b - admitted) for b in premain.values())
        print(f"| {step} | {best} | {n_in} | {p_in} |")
        if step >= 60:
            print(f"| … | {len(set().union(*remaining.values()))} classes more | | |")
            break


def main():
    if len(sys.argv) >= 5 and sys.argv[1] == "run":
        data = run(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5:])
        recs = data["programs"]
        print(f"{len(recs)} files, {sum(r['export'] == 0 for r in recs)} exported")
    elif len(sys.argv) >= 3 and sys.argv[1] == "report":
        flags = sys.argv[3:]
        view = "own" if "--own" in flags else "std-opaque" if "--std-opaque" in flags else "closure"
        report(sys.argv[2], "--instances" in flags, view)
    elif len(sys.argv) in (3, 4) and sys.argv[1] == "reach":
        reach(sys.argv[2], sys.argv[3] if len(sys.argv) == 4 else None)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
