#!/usr/bin/env python3
"""Which core.md rules real programs meet, and what each costs (docs/research/rule-census.md).

    scripts/rule_census.py run <weir> <out.json> <set> [files…]
    scripts/rule_census.py report <out.json>… [--sites <dir>] [--markdown]

`run` runs `<weir> check` on every file of a set with `WEIR_RULE_CENSUS` naming a scratch file,
which a census build of the checker (the spike branch `r8900-rulecensus-spike`, its diff in
spikes/r8900-rule-census/census.patch) fills with the units it checked and the rules each met;
`weir` without the counters writes nothing and every rule reads unmet. The sets:
  real      examples/**/*.weir, tests/std/*.weir, bench/**/*.weir, wgrep/*.weir (scripts/kernel_census.py's)
  selfhost  selfhost/*.weir (the self-hosted front end; its modules counted once)
  agent     spikes/agent-bench/results/*/trials/*/main.weir (outside authors' final programs)
  oracle    tests/rust-oracle/**/*.weir (Rust's tests, translated: outside-authored)
  std       std/*.weir, each read as a program of its own (the library the others call)
  files     the files named after the set

A unit is what the checker checks one at a time: a function, an extern with a body, a handler,
a struct's drop glue, a `const` initialiser, or a declaration checked outside any body (`decl`).
A unit meets a rule when the checker consulted the rule with an obligation the unit's code
creates (the census build's `census::hit` sites). A unit of the program's entry file counts once
per program; one of a module it loads counts once per directory, so a module several programs
load counts once. The package rules (`PACKAGE_RULES`) are judged on `weir.pkg` files, before
any unit: a program meets one when its package's manifest holds what the rule judges.

`report` joins the runs with each rule's cost: its clause-equivalents (scripts/metrics.py), the
hole decisions whose title head names it, the corpus cases naming it (an accept case's header,
a reject case's `//~ ERROR`), the src/check lines implementing it (`--sites`: the spike's
sites-*.md tables), the docs/roadmap.md "Checker precision" entries placed on it (`PRECISION`)
and whether docs/status.md's "Numbers" owes it an attempt (scripts/metrics.py's lists). Each
cost is divided by its mean over the rules and the five summed; the table is ranked by that sum
over one plus the units of the real, selfhost and agent sets that meet the rule.
"""

import concurrent.futures
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import metrics  # noqa: E402

# The rules `src/package.rs` judges on manifests and interface files (core.md §7), outside any
# unit, and what in a `weir.pkg` brings each an obligation: being in a package (each file's
# `pub` items against its `.iface`), any `dep` line (each is resolved, named, cycle-checked and
# its unsafe grant compared), a git source (pinned by the lockfile), a ceiling (`with { … }`).
PACKAGE_RULES = {
    "R-Interface": lambda deps, ceil, git: True,
    "R-DepSource": lambda deps, ceil, git: bool(deps),
    "R-DepName": lambda deps, ceil, git: bool(deps),
    "R-DepCycle": lambda deps, ceil, git: bool(deps),
    "R-UnsafeDep": lambda deps, ceil, git: bool(deps),
    "R-Lock": lambda deps, ceil, git: git,
    "R-Ceiling": lambda deps, ceil, git: ceil,
}

# Each docs/roadmap.md "Checker precision" entry (by its first words) and the rules whose
# judgement refuses its programs, as placed by hand at b598c14a9 (rule-census.md "Cost"). An
# entry not here fails `report`: place it.
PRECISION = {
    "In a `shared` handler a `mut` field is a cell": ["R-ShareCap"],
    "Index facts relate two variables": ["R-PanicSite"],
    "Two spawned children that each write": ["R-Spawn"],
    "A spawned child that calls a callback parameter": ["R-Spawn"],
    "A `throw(…)` written directly in a `with` body": ["W-ExplicitDrop"],
    "Three messages still print a core spelling": ["R-Migrate"],
    "A `match` guard over a binder": ["R-PanicSite"],
    "A type-mismatch message erases regions": ["W-Type"],
    "`Copied`'s items over a generic": ["R-Escape"],
    "A literal in a handler clause fixes": ["R-IntLit"],
    "A closure written inside `with a { … }`": ["W-Cap"],
    "Effect bounds refuse some sound programs": ["R-BoundSupply", "R-DropRow"],
    "A `terminal` handler clause may not": ["R-Terminal"],
    "Under a nursery whose frames come from": ["R-Migrate"],
    "A call handed a shared borrow of an `Rc`": ["R-Loan", "R-Spawn"],
    "An `&mut` result of a call given": ["R-Loan"],
    "Two bindings spelled alike": ["R-Loan"],
    "An `&mut` held in an `Rc`, `Ref` or `Gen` payload": ["R-Owner"],
    "No `&mut` is made into storage": ["R-Owner"],
    "On an array a `Ref` or `Rc` reaches": ["R-RegionRef"],
    "A type whose destructor takes an `Alloc`": ["R-DropRow"],
    "Destroying a `dyn` box": ["R-Dyn"],
    "A view made inside a loop": ["R-Loan"],
    "A task that opens a nursery over a `shared` allocator": ["R-SharedState"],
    "A read-only closure that captures a handler state field": ["R-Loan"],
    "An owner (`Box`, `Vec`, inner `Rc`": ["R-Owner"],
    "An exclusive handler's operation that returns a borrow": ["R-HandOut"],
    "Copying an `&mut` and then using the original": ["R-Loan"],
    "A borrow taken through an `Rc` keeps its holder": ["R-Owner"],
    "A result of a handler's own capability": ["R-HandOut"],
    "A handler clause, `finally` block or `drop` body that passes": ["R-Owner"],
    "An abort guard whose handler suspends": ["R-Migrate"],
    "Reassigning a cursor": ["R-Loan"],
    "A struct's field cannot be moved out": ["W-Move"],
    "A closure's captures are coarser": ["W-ClosureBorrow"],
    "Indexing borrows the whole array": ["R-Loan"],
    "A variable declared without a value": ["R-Init"],
    "After a call passing two `&mut` arguments": ["R-Footprint"],
    "`xs.len() - 1` right after": ["R-OverflowFact"],
    "A method call on one field of `self`": ["R-Loan"],
    "A `&mut T` is not accepted where": ["W-Type"],
}

USAGE_SETS = ("real", "selfhost", "agent")


def files_of(kind, rest):
    g = lambda p: sorted(ROOT.glob(p))  # noqa: E731
    if kind == "real":
        fs = g("examples/**/*.weir") + g("tests/std/*.weir") + g("bench/**/*.weir") + g("wgrep/*.weir")
    elif kind == "selfhost":
        fs = g("selfhost/*.weir")
    elif kind == "agent":
        fs = g("spikes/agent-bench/results/*/trials/*/main.weir")
    elif kind == "oracle":
        fs = g("tests/rust-oracle/**/*.weir")
    elif kind == "std":
        fs = g("std/*.weir")
    elif kind == "files":
        return rest
    else:
        sys.exit(f"unknown set {kind}")
    return [str(f.relative_to(ROOT)) for f in fs]


def manifest(f):
    """The package rules the nearest `weir.pkg` above `f` brings obligations under."""
    d = (ROOT / f).resolve().parent
    while d != ROOT and d != d.parent:
        m = d / "weir.pkg"
        if m.exists():
            lines = [ln.split("#")[0].strip() for ln in m.read_text().splitlines()]
            deps = [ln for ln in lines if ln.startswith("dep ")]
            ceil = any("with {" in ln for ln in lines if ln.startswith(("dep ", "app ", "lib ", "package ")))
            git = any(" git " in ln for ln in deps)
            return sorted(r for r, met in PACKAGE_RULES.items() if met(deps, ceil, git))
        d = d.parent
    return []


def run_one(weir, f):
    with tempfile.NamedTemporaryFile("r", suffix=".census") as t:
        env = dict(os.environ, WEIR_RULE_CENSUS=t.name)
        p = subprocess.run([weir, "check", f], cwd=ROOT, env=env, capture_output=True, text=True)
        units, hits = set(), set()
        for line in Path(t.name).read_text().splitlines():
            parts = line.split("\t")
            if parts[0] == "unit":
                units.add(tuple(parts[1:4]))
            elif parts[0] == "hit":
                hits.add(tuple(parts[1:5]))
    return {
        "file": f,
        "exit": p.returncode,
        "units": sorted(units),
        "hits": sorted(hits),
    }


def run(weir, out, kind, rest):
    files = files_of(kind, rest)
    jobs = int(os.environ.get("WEIR_TEST_JOBS", "4"))
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        recs = list(ex.map(lambda f: run_one(weir, f), files))
    Path(out).write_text(json.dumps({"set": kind, "programs": recs}))
    hit = sum(1 for r in recs if r["hits"])
    print(f"{len(recs)} files, {sum(r['exit'] == 0 for r in recs)} accepted, {hit} with a rule met")


def unit_key(prog, kind, name, own):
    """A unit counted once: an entry file's per program, a module's per directory."""
    where = prog if own == "entry" else str(Path(prog).parent)
    return (where, kind, name)


def loaded_modules(recs):
    """The files checked on their own (no `main`: W-Name, which the census run ignores) that a
    program of the same directory loads: their units are counted where that program loads them,
    named `<item>__<module>…`, so read on their own they would count twice under other names."""
    loaded = defaultdict(set)
    for r in recs:
        for _, name, own in r["units"]:
            if own == "module":
                loaded[str(Path(r["file"]).parent)].add(name)
    out = set()
    for r in recs:
        if ["fn", "main", "entry"] in r["units"]:
            continue
        stem = "__" + Path(r["file"]).stem
        if any(stem in n for n in loaded.get(str(Path(r["file"]).parent), ())):
            out.add(r["file"])
    return out


def usage(runs):
    """{set: (programs, {rule: programs meeting}, units, {rule: units meeting})}; a program is a
    file of the set but the modules its programs load (`loaded_modules`)."""
    out = {}
    for data in runs:
        progs, units = set(), set()
        p_met, u_met = defaultdict(set), defaultdict(set)
        skip = loaded_modules(data["programs"])
        for r in data["programs"]:
            if r["file"] in skip:
                continue
            progs.add(r["file"])
            for kind, name, own in r["units"]:
                units.add(unit_key(r["file"], kind, name, own))
            for kind, name, own, rule in r["hits"]:
                u_met[rule].add(unit_key(r["file"], kind, name, own))
                p_met[rule].add(r["file"])
            for rule in manifest(r["file"]):
                p_met[rule].add(r["file"])
        prev = out.get(data["set"])
        if prev:
            progs |= prev[0]
            units |= prev[2]
            for k, v in prev[1].items():
                p_met[k] |= v
            for k, v in prev[3].items():
                u_met[k] |= v
        out[data["set"]] = (progs, p_met, units, u_met)
    return out


def hole_counts(text):
    """{rule: hole decisions whose title head (before its first parenthesis) names it}."""
    out = defaultdict(list)
    for n, title, _ in metrics.entries(text):
        if metrics.is_hole(title):
            for r in set(metrics.RULE_NAME.findall(title.split("(")[0])):
                out[r].append(n)
    return out


def corpus_counts():
    """{rule: corpus cases naming it}: an accept case's header after its ✅, a reject case's
    `//~ ERROR` lines."""
    out = defaultdict(int)
    for f in (ROOT / "tests" / "corpus" / "accept").glob("*.w"):
        head = f.read_text().split("\n", 1)[0]
        for r in set(metrics.RULE_NAME.findall(head.split("✅")[-1])):
            out[r] += 1
    for f in (ROOT / "tests" / "corpus" / "reject").glob("*.w"):
        rs = set(re.findall(r"//~ ERROR ([RW]-[A-Za-z0-9-]+)", f.read_text()))
        for r in rs:
            out[r] += 1
    return out


def precision_counts():
    """{rule: roadmap "Checker precision" entries placed on it}; exits on an unplaced entry."""
    text = (ROOT / "docs" / "roadmap.md").read_text()
    sec = text.split("**Checker precision**", 1)[1].split("\n**", 1)[0]
    out = defaultdict(int)
    for line in sec.splitlines():
        if not line.startswith("- "):
            continue
        rules = [rs for k, rs in PRECISION.items() if line[2:].startswith(k)]
        if len(rules) != 1:
            sys.exit(f"rule_census: place this precision entry in PRECISION: {line[:90]}")
        for r in rules[0]:
            out[r] += 1
    return out


def site_lines(d):
    """{rule: src/check lines estimated to implement it}, from the spike's sites-*.md tables'
    fourth column (`~N`)."""
    out = {}
    for f in sorted(Path(d).glob("sites-*.md")):
        for line in f.read_text().splitlines():
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if len(cells) >= 4 and re.fullmatch(r"[RW]-[A-Za-z0-9-]+", cells[0].strip("`")):
                m = re.search(r"(\d[\d,]*)", cells[3])
                out[cells[0].strip("`")] = int(m.group(1).replace(",", "")) if m else 0
    return out


def report(paths, sites, markdown):
    runs = [json.loads(Path(p).read_text()) for p in paths]
    use = usage(runs)
    core = (ROOT / "docs" / "core.md").read_text()
    spec = metrics.spec_sections(core)
    clauses = metrics.rules(spec)
    eqs = metrics.clause_eqs(core)
    text = metrics.decisions_text()
    holes = hole_counts(text)
    owed = metrics.owed_attempts(text)
    grown = metrics.size_owed(eqs, text)
    cases = corpus_counts()
    prec = precision_counts()
    lines = site_lines(sites) if sites else {}
    rules = sorted(clauses)
    cost_parts = {
        "eq": {r: eqs.get(r, 0.0) for r in rules},
        "holes": {r: len(holes.get(r, [])) for r in rules},
        "cases": {r: cases.get(r, 0) for r in rules},
        "lines": {r: lines.get(r, 0) for r in rules},
        "precision": {r: prec.get(r, 0) for r in rules},
    }
    means = {k: (sum(v.values()) / len(v)) or 1 for k, v in cost_parts.items()}
    cost = {r: sum(cost_parts[k][r] / means[k] for k in cost_parts) for r in rules}

    def units(s, r):
        return len(use[s][3].get(r, ())) if s in use else None

    def progs(s, r):
        return len(use[s][1].get(r, ())) if s in use else None

    real_units = {r: sum(units(s, r) or 0 for s in USAGE_SETS) for r in rules}
    ratio = {r: cost[r] / (1 + real_units[r]) for r in rules}
    order = sorted(rules, key=lambda r: (-ratio[r], r))
    sets = [s for s in (*USAGE_SETS, "oracle", "std") if s in use]
    head = ["rank", "rule"]
    for s in sets:
        head += [f"{s} progs", f"{s} units"]
    head += ["clause-eq", "holes", "cases", "src lines", "precision", "owed", "cost", "cost/(1+units)"]
    rows = []
    for i, r in enumerate(order, 1):
        row = [i, r]
        for s in sets:
            row += [progs(s, r), units(s, r)]
        o = []
        if r in owed:
            o.append(f"{len(owed[r][1])} holes")
        if r in grown:
            o.append("size")
        row += [f"{eqs.get(r, 0):.1f}", cost_parts["holes"][r], cost_parts["cases"][r],
                cost_parts["lines"][r], cost_parts["precision"][r], ", ".join(o) or "",
                f"{cost[r]:.2f}", f"{ratio[r]:.3f}"]
        rows.append(row)
    totals = ", ".join(f"{s}: {len(use[s][0])} programs, {len(use[s][2])} units" for s in sets)
    print(f"sets: {totals}; cost-part means: " + ", ".join(f"{k} {v:.2f}" for k, v in means.items()))
    if markdown:
        print("| " + " | ".join(head) + " |")
        print("|" + "---|" * len(head))
        for row in rows:
            print("| " + " | ".join("" if v is None else str(v) for v in row) + " |")
    else:
        for row in rows:
            print("  ".join("-" if v is None else str(v) for v in row))
    unmet = [r for r in rules if not any(progs(s, r) for s in sets)]
    print(f"\nrules no program of {', '.join(sets)} meets ({len(unmet)}): {', '.join(unmet)}")
    outside = [r for r in rules if not any(progs(s, r) for s in USAGE_SETS)]
    print(f"rules no program of {', '.join(s for s in USAGE_SETS if s in use)} meets ({len(outside)}): {', '.join(outside)}")


def main():
    a = sys.argv[1:]
    if len(a) >= 4 and a[0] == "run":
        run(a[1], a[2], a[3], a[4:])
    elif len(a) >= 2 and a[0] == "report":
        sites = a[a.index("--sites") + 1] if "--sites" in a else None
        paths = [p for i, p in enumerate(a[1:], 1) if not p.startswith("--") and a[i - 1] != "--sites"]
        report(paths, sites, "--markdown" in a)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
