#!/usr/bin/env python3
"""The numbers of docs/guarantees.md and of the public pages, and the check that keeps them current.

  guarantees.py --write          rewrite the generated block of docs/guarantees.md and every count the
                                 public pages mark (scripts/pages.py: README.md, CHANGELOG.md,
                                 docs/design.md, docs/roadmap.md, the landing page)
  guarantees.py --check          exit 1, naming the line, when the block is stale, a `theorem <name>`
                                 the document cites is not a theorem under model/KW, a monitor of
                                 docs/core.md §8 has no row or a row names no monitor of §8, or
                                 scripts/pages.py finds a stale marked count or a broken link
  --root <dir>                   the tree to read (default: this checkout; scripts/guarantees_test.sh)

What it counts, per monitor of core.md §8 (an entry `### 8.N <name>` whose name is a monitor's,
so 8.0 *Checker state* and 8.15 *Case backlog* are not): the reject cases of tests/corpus carrying
`//~ UNCHECKED violation <name>`, how many of them model/inside.txt (the pinned Kernel W fragment)
lists, whether the Lean machine has the monitor (`Monitor.name` in model/KW/Semantics.lean), and the
theorems the document's row cites. `just harness lint` runs the check.
"""
import re
import sys
from pathlib import Path

import pages

DOC = "docs/guarantees.md"
BEGIN = "<!-- guarantees.py: begin generated block; edit scripts/guarantees.py, then run it with --write -->"
END = "<!-- guarantees.py: end generated block -->"
MONITOR_ENTRY = re.compile(r"^### (8\.\d+) ([a-z][a-z-]*)$")
ROW = re.compile(r"^### (8\.\d+) (\S+)")
ROWS_SECTION = "## Run-time monitors"
CITED = re.compile(r"`theorem ([^`\s]+)`")
UNCHECKED = re.compile(r"^//~ UNCHECKED violation (\S+)\s*$", re.M)
LEAN_THEOREM = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|nonrec)\s+)*theorem\s+([^\s:({\[]+)", re.M)
LEAN_MONITOR = re.compile(r'^\s*\|\s*\.\w+\s*=>\s*"([a-z-]+)"', re.M)


def monitors(root):
    """[(section, name)] of core.md §8's monitor entries, in order."""
    out, inside = [], False
    for line in (root / "docs/core.md").read_text().splitlines():
        if line.startswith("## "):
            inside = line.startswith("## 8.")
            continue
        m = MONITOR_ENTRY.match(line)
        if inside and m:
            out.append((m.group(1), m.group(2)))
    return out


def corpus(root):
    """(cases, reject cases, {monitor: [case paths relative to tests/corpus]})."""
    base = root / "tests/corpus"
    cases = sorted(p for p in base.rglob("*.w"))
    by = {}
    reject = 0
    for p in cases:
        rel = p.relative_to(base).as_posix()
        if not rel.startswith("reject/"):
            continue
        reject += 1
        for name in set(UNCHECKED.findall(p.read_text())):
            by.setdefault(name, []).append(rel)
    return len(cases), reject, by


def model_monitors(root):
    text = (root / "model/KW/Semantics.lean").read_text()
    body = text.split("def Monitor.name", 1)[1].split("\n\n", 1)[0]
    return set(LEAN_MONITOR.findall(body))


def theorems(root):
    """Every name declared `theorem <name>` under model/KW."""
    return {n for p in (root / "model/KW").rglob("*.lean") for n in LEAN_THEOREM.findall(p.read_text())}


def rows(doc_lines):
    """{section: (name, first line number, [theorems cited in the row])} of the document's rows."""
    out, inside, cur = {}, False, None
    for n, line in enumerate(doc_lines, 1):
        if line.startswith("## "):
            inside = line.strip() == ROWS_SECTION
            cur = None
            continue
        m = ROW.match(line)
        if inside and m:
            cur = m.group(1)
            out[cur] = (m.group(2), n, [])
            continue
        if cur:
            out[cur][2].extend(CITED.findall(line))
    return out


def block(root, doc_lines):
    mons = monitors(root)
    total, reject, by = corpus(root)
    inside = {l.strip() for l in (root / "model/inside.txt").read_text().splitlines() if l.strip()}
    have = model_monitors(root)
    cited = rows(doc_lines)
    out = [BEGIN, "",
           "| § | monitor | reject cases with its `UNCHECKED` line (*monitored*) | of them inside Kernel W (*model-diffed*) "
           "| in the Lean machine | theorems the row cites, each found under model/KW |",
           "|---|---|---|---|---|---|"]
    for sec, name in mons:
        cases = by.get(name, [])
        ins = sum(c in inside for c in cases)
        thms = cited.get(sec, (None, 0, []))[2]
        shown = ", ".join(f"`{t}`" for t in dict.fromkeys(thms)) or "none"
        out.append(f"| {sec} | `{name}` | {len(cases)} | {ins} | {'yes' if name in have else 'no'} | {shown} |")
    unchecked = sorted({c for cs in by.values() for c in cs})
    inside_cases = [c for c in inside if (root / "tests/corpus" / c).exists()]
    inside_surface = [c for c in inside if c.startswith("surface/") and (root / "tests" / c).exists()]
    out += ["",
            f"Corpus: {total} cases, {reject} of them reject cases; {len(unchecked)} reject cases carry an "
            f"`UNCHECKED violation` line. Kernel W (model/inside.txt): {len(inside_cases)} cases, "
            f"{sum(c.startswith('reject/') for c in inside_cases)} of them reject cases, "
            f"{sum(c in inside for c in unchecked)} with an `UNCHECKED violation` line; "
            f"{len(inside_surface)} surface programs, model-diffed through their Core W elaboration. "
            f"Monitors of core.md §8: {len(mons)}; in the Lean machine: {sum(n in have for _, n in mons)}.",
            "", END]
    return out


def findings(root):
    root = Path(root)
    path = root / DOC
    if not path.exists():
        return [f"{DOC}: missing (scripts/guarantees.py)"]
    lines = path.read_text().splitlines()
    problems = []
    try:
        b, e = lines.index(BEGIN), lines.index(END)
    except ValueError:
        return [f"{DOC}: no generated block (its markers are scripts/guarantees.py's BEGIN and END)"]
    want = block(root, lines)
    have = lines[b:e + 1]
    for i in range(max(len(want), len(have))):
        w = want[i] if i < len(want) else "<nothing>"
        h = have[i] if i < len(have) else "<nothing>"
        if w != h:
            problems.append(f"{DOC}:{b + i + 1}: stale generated line: has `{h}`, the sources give `{w}`; "
                            "run python3 scripts/guarantees.py --write")
            break
    mons = dict(monitors(root))
    got = rows(lines)
    for sec, name in mons.items():
        if sec not in got:
            problems.append(f"{DOC}: core.md §{sec} `{name}` is a monitor with no row (`### {sec} {name}` under {ROWS_SECTION})")
    for sec, (name, n, _) in got.items():
        if mons.get(sec) != name:
            problems.append(f"{DOC}:{n}: row `{sec} {name}` names no monitor of core.md §8"
                            + (f" (§{sec} is `{mons[sec]}`)" if sec in mons else ""))
    known = theorems(root)
    for n, line in enumerate(lines, 1):
        for t in CITED.findall(line):
            if t not in known:
                problems.append(f"{DOC}:{n}: cites `theorem {t}`, which is no theorem under model/KW")
    return problems + pages.findings(root)


def main(argv):
    root = Path(__file__).resolve().parent.parent
    if "--root" in argv:
        root = Path(argv[argv.index("--root") + 1]).resolve()
    if "--write" in argv:
        path = root / DOC
        lines = path.read_text().splitlines()
        b, e = lines.index(BEGIN), lines.index(END)
        path.write_text("\n".join(lines[:b] + block(root, lines) + lines[e + 1:]) + "\n")
        pages.write(root)
        problems = findings(root)
        for p in problems:
            print(p)
        return 1 if problems else 0
    if "--check" in argv:
        problems = findings(root)
        for p in problems:
            print(p)
        print(f"guarantees: {len(problems)} finding(s)" if problems else "guarantees: ok")
        return 1 if problems else 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
