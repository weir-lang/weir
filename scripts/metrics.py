#!/usr/bin/env python3
"""Convergence metrics for docs/metrics.md: is the checker getting simpler and sounder?

Prints one markdown table row (`--row`) or a readable report (default). Every number is
recomputed from the tree, so a row appended to docs/metrics.md is reproducible from its commit.
`--compile` prints the compile-cost rows instead (`--compile --header` their table header).
`--rule R-X` prints one rule's words and clause-equivalents. `--fuzz-row '<mutate line>'` formats
the mutation fuzzer's summary line (`mutate: N mutants, …`) as a row of the "Fuzzer exposure" table
(`--commit`, default HEAD; `--seed`, default the line's `WEIR_MUT_SEED`); `--fuzz-row -` passes
standard input through and then prints the row of the run's summary line (`just mutate`,
`just mutate-set`). `--kernel-reach` prints the real functions and programs inside Kernel W
(`scripts/kernel_census.py reach`) at the tree's commit, read by `--weir <path>` (default the
tree's `target/release/weir`, built from the commit first).
"""

import os
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
RULE = re.compile(r"^\*\*([RW]-[A-Za-z0-9-]+)[^*]*\*\*")
CLAUSE = re.compile(r"^\d+\. ")
# A decision log entry's first line: its number, then its title in emphasis. Its paragraph may go on in
# lines indented by exactly two spaces (process.md §7), which `logical_lines` joins to it.
DECISION = re.compile(r"^(\d+)\. \*")
CONTINUATION = re.compile(r"^  \S")
# A sentence ends at ". "; code spans are dropped first, and table, indented and fence lines are
# skipped: the measure `tests/spec.rs` (`core_md_states_every_rule_in_format`) holds at 400.
SENTENCE = re.compile(r"\. ")
# Clause-equivalents divide a rule's words by this fixed clause length (the median rule's words per
# clause was 34.8 at decision 600), so rules that all grow in words still count as growing.
CLAUSE_WORDS = 35
# process.md §2.3's size trigger: a rule past SIZE_CEILING clause-equivalents is owed an attempt
# when it has none, or has grown by SIZE_GROWTH since its last one (decision 2067).
SIZE_CEILING = 20
SIZE_GROWTH = 3
# A decision's whole title (`NNNN. *Title (files; cases).* Body.`, process.md §1): from the `*`
# after the number to the first `.*` followed by a space or the line's end, so the emphasis, code
# spans and globs a title holds (`*Handing*`, `` `*self` ``, `R-box-value-*`) do not end it. An
# entry whose title has no closing period (4000–4009's bold titles, 135's question, 4315's colon,
# 34 in all before 7820) ends at the first `*` followed by a space or the line's end.
TITLE = re.compile(r"^(\d+)\. \*(.*?)\.\*(?=\s|$)")
BARE_TITLE = re.compile(r"^(\d+)\. \*(.*?)\*(?=\s|$)")
RULE_NAME = re.compile(r"\b([RW]-[A-Z][A-Za-z0-9]*(?:-[A-Z][A-Za-z0-9]*)*)")
# process.md §1.1's tag, in the title's parenthesis: `(hole, found by …)`, `(reported hole)`,
# `(soundness hole, …)`, `(a hole found …)`, `(defect and hole, …)`; the tag alone makes a hole
# decision, so a title that only mentions a hole (`fixes hole 4956`, `not a checker hole`, an
# f-string hole) is none.
HOLE_TAG = re.compile(
    r"\((?:[^()]{0,40}[;,]\s*)?(?:(?:a|reported|soundness|defect and)\s+)?holes?\b|unchecked-run hole"
)
NOT_HOLE = re.compile(r"not a (?:monitor )?hole")
# A §2.3 attempt's title says so as one of its own items (`…, a simplification attempt (…`,
# `(simplification attempt, …`); a hole found while preparing one (`for R-Dyn's simplification
# attempt`) is none. WP1c's (decisions 144, 153–156) predate that wording.
ATTEMPT = re.compile(
    r"(?:^|[(:;,]\s*)(?:an? |the )?(?:simplification (?:attempt|check)|§2\.3 attempt)|\(WP1c, "
)
# A hole's finder: the first decision its `found by|while|during|in …` names before a `;`.
FOUND_BY = re.compile(r"\bfound (?:by|while|during|in)\b[^;]*?\bdecision (\d+)")
# A find an attempt states is outside the root cause it restated still counts toward the next.
OUTSIDE = re.compile(r"\boutside its kernel\b")
# The holes a §2.3 attempt examined, right after its title (decision 3500): a list, which alone
# leaves its rules' count, so a hole an attempt beside it never looked at keeps counting; or,
# for an attempt before 3500, `all before N`, every earlier hole but those `except` names
# (found by an attempt that ran beside it, which it did not examine).
EXAMINED = re.compile(r"\s*\*\*Holes examined:\*\* (none|\d+(?:, \d+)*|all before (\d+)(?: except (\d+(?:, \d+)*))?)\.")
GRANDFATHERED = 3500
# The hole and finding decisions a decision closes as a class (process.md §1 item 5), right after
# its title or its `**Holes examined:**` list, and the route-matrix rows it closed (`just
# matrices-diff`'s `closed` count): a design change that retires a class counts what it retired.
CLOSES = re.compile(r"\s*\*\*Closes:\*\* (\d+(?:, \d+)*)(?:; (\d{1,3}(?:,\d{3})+|\d+) matrix rows?)?\.")
LIST_HEAD = re.compile(r"\s*\*\*(Holes examined|Closes):\*\*")
LISTS = {"Holes examined": EXAMINED, "Closes": CLOSES}
FORMS = {
    "Holes examined": "`**Holes examined:** 3080, 3141.` (decision numbers joined by `, `, ending in a period),"
    " `**Holes examined:** none.`, or below 3500 `**Holes examined:** all before N except 3080, 3141.`",
    "Closes": "`**Closes:** 7379, 7690.` or `**Closes:** 7379, 7690; 1,046 matrix rows.` (decision numbers"
    " joined by `, `, then optionally `; N matrix rows`, ending in a period)",
}

# The mutation fuzzer's summary line (tests/mutate.rs), and its seed when the line carries it.
FUZZ_LINE = re.compile(r"mutate: (\d+) mutants, (\d+) accepted, (\d+) unparsed, (\d+) findings")
FUZZ_SEED = re.compile(r"\(WEIR_MUT_SEED=(\d+)\)")
FUZZ_COLUMNS = ["commit", "seed", "mutants", "accepted", "findings", "findings per accepted mutant"]


class LogError(Exception):
    """A decision log entry or command-line value `scripts/metrics.py` cannot read; the message
    names it."""


def logical_lines(text):
    """The lines of `text`, each decision entry's continuation lines (indented by exactly two spaces,
    right after it) joined to it by a space; older entries' nested lists are indented further."""
    out, entry = [], False
    for line in text.splitlines():
        if entry and CONTINUATION.match(line):
            out[-1] += " " + line[2:]
            continue
        entry = bool(DECISION.match(line))
        out.append(line)
    return out


def entries(text):
    """Every decision entry: `(number, title, {list name: match})`, the lists those right after the
    title (`**Holes examined:**`, `**Closes:**`). Raises LogError on a list that does not parse."""
    for line in logical_lines(text):
        m = TITLE.match(line) or BARE_TITLE.match(line)
        if not m:
            continue
        n, pos, found = int(m.group(1)), m.end(), {}
        while h := LIST_HEAD.match(line, pos):
            kind = h.group(1)
            e = LISTS[kind].match(line, pos)
            if not e or kind in found:
                raise LogError(
                    f"decision {n}: its `**{kind}:**` list does not parse; expected {FORMS[kind]};"
                    f" found `{line[pos:h.end() + 60].strip()}…`"
                )
            found[kind], pos = e, e.end()
        yield n, m.group(2), found


def is_hole(title):
    """A hole decision (process.md §1.1): its title carries the tag, and it is no §2.3 attempt."""
    return bool(HOLE_TAG.search(title)) and not NOT_HOLE.search(title) and not ATTEMPT.search(title)


def spec_sections(text):
    """core.md split into its normative top-level sections §1-§4 (rules and monitors)."""
    out, cur = [], None
    for line in text.splitlines():
        m = re.match(r"^## (\d+)\.", line)
        if m:
            cur = int(m.group(1))
        if cur is not None and 1 <= cur <= 4:
            out.append(line)
    return out


def rules(lines):
    """{rule name: clause count}, over §3's rule format (core.md "How this spec is written")."""
    counts, cur = {}, None
    for line in lines:
        m = RULE.match(line)
        if m:
            cur = m.group(1)
            counts.setdefault(cur, 0)
        elif line.startswith("## ") or line.startswith("### "):
            cur = None
        elif cur and CLAUSE.match(line):
            counts[cur] += 1
    return counts


def rule_words(lines):
    """{rule name: [words per clause]}: a clause is its numbered line and the indented lines under it;
    code spans count one word."""
    out, cur, inclause = {}, None, False
    for line in lines:
        m = RULE.match(line)
        if m:
            cur, inclause = m.group(1), False
            out.setdefault(cur, [])
        elif line.startswith("## ") or line.startswith("### "):
            cur = None
        elif cur and CLAUSE.match(line):
            out[cur].append(len(re.sub(r"`[^`]*`", "x", line).split()))
            inclause = True
        elif cur and inclause and line.startswith((" ", "\t")) and line.strip():
            out[cur][-1] += len(re.sub(r"`[^`]*`", "x", line).split())
        else:
            inclause = False
    return out


def owed_attempts(text):
    """{rule: (last §2.3 attempt or None, [hole decisions counting])} for rules named in the head
    of three or more hole titles that no attempt naming the rule cleared (process.md §2.3): an
    attempt clears the holes its `**Holes examined:**` list cites, whatever their order, or, before
    decision 3500, every hole numbered before it but its `except` list. A hole the rule's last
    attempt before it found (`found by … decision N`, N that attempt; decision 3270) does not count
    unless its title says `outside its kernel`. Raises LogError on an attempt without a well-formed
    list."""
    attempts, holes = {}, []
    for n, title, lists in entries(text):
        named = set(RULE_NAME.findall(title.split("(")[0]))
        if ATTEMPT.search(title):
            e = lists.get("Holes examined")
            if not e:
                raise LogError(f"decision {n}, a §2.3 attempt, has no `**Holes examined:**` list right after"
                               f" its title; expected {FORMS['Holes examined']}")
            if e.group(2) and (int(e.group(2)) != n or n >= GRANDFATHERED):
                raise LogError(f"decision {n}: `all before {e.group(2)}` is the form of an attempt below"
                               f" {GRANDFATHERED} naming its own number; list the holes it examined")
            if e.group(2):
                kept = set(map(int, e.group(3).split(", "))) if e.group(3) else set()
                attempts[n] = (named, set(), n, kept)
            else:
                cited = set() if e.group(1) == "none" else set(map(int, e.group(1).split(", ")))
                attempts[n] = (named, cited, None, set())
        elif is_hole(title):
            found = FOUND_BY.search(title)
            holes.append((n, named, int(found.group(1)) if found else None, bool(OUTSIDE.search(title))))
    last = {}
    for a, (named, *_) in attempts.items():
        for r in named:
            last[r] = max(last.get(r, a), a)

    def clears(a, h, r):
        rs, cited, before, kept = attempts[a]
        return r in rs and (h in cited or (before is not None and h < before and h not in kept))

    count = {}
    for n, named, finder, outside in holes:
        for r in named:
            prior = max((a for a, (rs, *_) in attempts.items() if r in rs and a < n), default=None)
            if finder is not None and finder == prior and not outside:
                continue
            if not any(clears(a, n, r) and not (a == finder and outside) for a in attempts):
                count.setdefault(r, []).append(n)
    return {r: (last.get(r), ns) for r, ns in count.items() if len(ns) >= 3}


def last_attempts(text):
    """{rule: last §2.3 attempt naming it in its title's head}."""
    last = {}
    for n, title, _ in entries(text):
        if ATTEMPT.search(title):
            for r in RULE_NAME.findall(title.split("(")[0]):
                last[r] = n
    return last


def decision_files():
    """The decision log, oldest first: its parts `docs/decisions/<first>-<last>.md`, then the live
    docs/decisions.md (header, newest entries, known gaps)."""
    parts = sorted((ROOT / "docs" / "decisions").glob("*.md"), key=lambda p: int(p.stem.split("-")[0]))
    return [*parts, ROOT / "docs" / "decisions.md"]


def decisions_text():
    """Every numbered decision in order: the parts' text, then the live file's."""
    return "".join(p.read_text() for p in decision_files())


def decision_commits():
    """{decision number: first commit whose decision log holds it}, one pass over history."""
    log = subprocess.run(
        ["git", "-C", str(ROOT), "log", "--reverse", "-p", "--format=COMMIT %h", "--",
         "docs/decisions.md", "docs/decisions/"],
        capture_output=True, text=True,
    ).stdout
    out, cur = {}, None
    for line in log.splitlines():
        if line.startswith("COMMIT "):
            cur = line[7:]
        elif line.startswith("+"):
            m = DECISION.match(line[1:])
            if m:
                out.setdefault(int(m.group(1)), cur)
    return out


def fuzz_row(line, commit, seed=None):
    """A "Fuzzer exposure" row (docs/metrics.md) of a `mutate: N mutants, A accepted, U unparsed,
    F findings …` line: the findings per accepted mutant, or with none found the 95% upper bound
    on that rate, 3/A (the rule of three)."""
    m = FUZZ_LINE.search(line)
    if not m:
        raise LogError(f"no `mutate: N mutants, A accepted, U unparsed, F findings` in `{line.strip()}`")
    mutants, accepted, _, findings = map(int, m.groups())
    if seed is None:
        s = FUZZ_SEED.search(line)
        if not s:
            raise LogError(f"the line names no seed (`WEIR_MUT_SEED=`); give `--seed`: `{line.strip()}`")
        seed = s.group(1)
    if findings:
        rate = f"{findings / accepted:.2e} ({findings}/{accepted})"
    elif accepted:
        rate = f"< {3 / accepted:.2e} (95%, 3/{accepted})"
    else:
        rate = "no mutant accepted"
    return "| " + " | ".join(map(str, [commit, seed, mutants, accepted, findings, rate])) + " |"


def arg(name):
    """The value after `name` on the command line, or None."""
    if name not in sys.argv:
        return None
    i = sys.argv.index(name)
    if i + 1 >= len(sys.argv):
        raise LogError(f"`{name}` takes a value")
    return sys.argv[i + 1]


def clause_eqs(core):
    return {r: sum(ws) / CLAUSE_WORDS for r, ws in rule_words(spec_sections(core)).items() if ws}


def size_owed(eqs, text):
    """{rule: (last attempt or None, clause-equivalents then or None)} for rules past SIZE_CEILING
    with no attempt, or grown by SIZE_GROWTH since their last (core.md as of that decision's
    commit; a rule absent then, renamed or split off, counts from its size now)."""
    last, commits, then = last_attempts(text), None, {}
    out = {}
    for r, e in eqs.items():
        if e <= SIZE_CEILING:
            continue
        att = last.get(r)
        if att is None:
            out[r] = (None, None)
            continue
        commits = commits if commits is not None else decision_commits()
        c = commits.get(att)
        if c is None:
            continue
        if c not in then:
            core = subprocess.run(
                ["git", "-C", str(ROOT), "show", f"{c}:docs/core.md"],
                capture_output=True, text=True,
            ).stdout
            then[c] = clause_eqs(core)
        base = then[c].get(r)
        if base is not None and e - base >= SIZE_GROWTH:
            out[r] = (att, base)
    return out


def longest_sentence(lines):
    longest = 0
    for line in lines:
        if line.startswith(("```", "|", " ")):
            continue
        prose = re.sub(r"`[^`]*`?", "", line)
        for s in SENTENCE.split(prose):
            longest = max(longest, len(s))
    return longest


def loc(paths):
    return sum(len(p.read_text().splitlines()) for p in paths)


def decisions(text):
    """(total, holes): a hole decision is one whose title carries process.md §1.1's tag (`is_hole`,
    the predicate the 3+ holes table counts by)."""
    total = max((int(m.group(1)) for line in text.splitlines() if (m := DECISION.match(line))), default=0)
    return total, sum(1 for _, title, _ in entries(text) if is_hole(title))


def closures(text):
    """{decision: (decisions it closes, matrix rows)} for each decision with a `**Closes:**` list."""
    out = {}
    for n, _, lists in entries(text):
        c = lists.get("Closes")
        if c:
            out[n] = (list(map(int, c.group(1).split(", "))), int((c.group(2) or "0").replace(",", "")))
    return out


def lean():
    files = list((ROOT / "model" / "KW").rglob("*.lean"))
    text = "\n".join(f.read_text() for f in files)
    theorems = len(re.findall(r"^(?:private )?(?:theorem|lemma) ", text, re.M))
    sorries = len(re.findall(r"\bsorry\b", text))
    return theorems, sorries


# The largest example programs, one per runtime shape (single-threaded, threaded `par`, completion I/O).
COMPILE_PROGRAMS = ["examples/stream.weir", "examples/kvd.weir", "examples/http/evented.weir"]
COMPILE_RUNS = 3


def real_clang():
    """`WEIR_CLANG`, else the first `clang` on PATH that is not a compiler-cache shim: a cache hit
    (kache, ccache, sccache) would count the cache lookup instead of the compile."""
    if "WEIR_CLANG" in os.environ:
        return os.environ["WEIR_CLANG"]
    for d in os.environ.get("PATH", "").split(os.pathsep):
        p = pathlib.Path(d) / "clang"
        if p.is_file() and os.access(p, os.X_OK) and p.resolve().name.startswith("clang"):
            return str(p)
    sys.exit("metrics: no clang on PATH outside a compiler cache; set WEIR_CLANG")


def instructions(cmd, env):
    """User-space instructions retired by `cmd` and its children (clang included), in millions:
    the minimum of COMPILE_RUNS runs, since instruction counts are near-deterministic and wall
    time is not."""
    best = None
    for _ in range(COMPILE_RUNS):
        r = subprocess.run(
            ["perf", "stat", "-x,", "-e", "instructions:u", "--"] + cmd,
            cwd=ROOT, env=env, capture_output=True, text=True,
        )
        if r.returncode != 0:
            sys.exit(f"metrics: {' '.join(cmd)} failed:\n{r.stderr}")
        line = next(l for l in r.stderr.splitlines() if "instructions" in l)
        n = int(line.split(",")[0])
        best = n if best is None else min(best, n)
    return round(best / 1e6)


def compile_cost(commit):
    """One row per COMPILE_PROGRAMS entry: its elaborated Core W lines, the instructions of
    `weir check`, `build --emit-llvm`, `build` and `build -O`, and the functions in its LLVM IR
    (one per native instance, plus closures and step functions)."""
    env = dict(os.environ, RUSTC_WRAPPER="", WEIR_CLANG=real_clang())
    subprocess.run(["cargo", "build", "--profile", "measure", "-q"], cwd=ROOT, env=env, check=True)
    weir = str(ROOT / "target" / "measure" / "weir")
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        out, ll = f"{tmp}/a.out", f"{tmp}/a.ll"
        # Warm `rt.c`'s object cache (one per toolchain and flags), so no row counts compiling it.
        for opt in (["-O"], []):
            subprocess.run([weir, "build", *opt, "-o", out, COMPILE_PROGRAMS[0]], cwd=ROOT, env=env, check=True)
        for prog in COMPILE_PROGRAMS:
            core = subprocess.run(
                [weir, "elaborate", prog], cwd=ROOT, env=env, capture_output=True, text=True, check=True,
            ).stdout
            row = [commit, f"`{prog.removeprefix('examples/')}`", len(core.splitlines())]
            for cmd in (
                ["check", prog],
                ["build", "--emit-llvm", "-o", ll, prog],
                ["build", "-o", out, prog],
                ["build", "-O", "-o", out, prog],
            ):
                row.append(instructions([weir] + cmd, env))
            # `ll` is the IR the `--emit-llvm` measurement wrote.
            row.append(sum(1 for l in pathlib.Path(ll).read_text().splitlines() if l.startswith("define ")))
            rows.append(row)
    return rows


COMPILE_COLUMNS = [
    "commit", "program", "Core W lines", "check Minstr", "emit IR Minstr", "build Minstr",
    "build -O Minstr", "LLVM functions",
]


def model_coverage(names):
    """Per rule of core.md, its reject cases and those inside the model's pinned fragment
    (model/inside.txt): `{rule: (cases, inside)}` for every rule some reject case names."""
    inside = set((ROOT / "model" / "inside.txt").read_text().split())
    cover = {}
    for case in sorted((ROOT / "tests" / "corpus" / "reject").glob("*.w")):
        named = set(re.findall(r"^//~ ERROR (\S+) @", case.read_text(), re.M)) & names
        for r in named:
            n, k = cover.get(r, (0, 0))
            cover[r] = (n + 1, k + (f"reject/{case.name}" in inside))
    return cover


def main():
    commit = subprocess.run(
        ["git", "-C", str(ROOT), "rev-parse", "--short", "HEAD"],
        capture_output=True, text=True,
    ).stdout.strip()
    dirty = subprocess.run(
        ["git", "-C", str(ROOT), "status", "--porcelain", "--untracked-files=no"],
        capture_output=True, text=True,
    ).stdout.strip()
    if dirty:
        commit = f"uncommitted on {commit}"
    if "--fuzz-header" in sys.argv:
        print("| " + " | ".join(FUZZ_COLUMNS) + " |")
        print("|" + "---|" * len(FUZZ_COLUMNS))
        return
    line = arg("--fuzz-row")
    if line is not None:
        if line == "-":
            # Passed through as it arrives, so a gate's log shows the run while it runs; a run
            # that printed no summary (a replay, a build failure) gets no row.
            line = ""
            sys.stdin.reconfigure(errors="replace")
            for got in sys.stdin:
                sys.stdout.write(got)
                sys.stdout.flush()
                if FUZZ_LINE.search(got):
                    line = got
            if not line:
                return
        print(fuzz_row(line, arg("--commit") or commit, arg("--seed")), flush=True)
        return
    if "--compile" in sys.argv:
        if "--header" in sys.argv:
            print("| " + " | ".join(COMPILE_COLUMNS) + " |")
            print("|" + "---|" * len(COMPILE_COLUMNS))
        else:
            for row in compile_cost(commit):
                print("| " + " | ".join(str(v) for v in row) + " |")
        return
    if "--kernel-reach" in sys.argv:
        weir = arg("--weir") or str(ROOT / "target" / "release" / "weir")
        if not os.access(weir, os.X_OK):
            raise LogError(f"no `weir` binary at {weir}: build the tree's release binary first")
        line = subprocess.run(
            [sys.executable, str(ROOT / "scripts" / "kernel_census.py"), "reach", weir],
            capture_output=True, text=True, check=True,
        ).stdout.strip()
        print(f"{commit}: {line}")
        return
    core = (ROOT / "docs" / "core.md").read_text()
    name = arg("--rule")
    if name is not None:
        ws = rule_words(spec_sections(core)).get(name)
        if not ws:
            raise LogError(f"core.md §1–§4 states no rule `{name}` with numbered clauses")
        print(f"{name}: {sum(ws)} words in {len(ws)} clauses, {sum(ws) / CLAUSE_WORDS:.1f}"
              f" clause-equivalents (words / {CLAUSE_WORDS}), longest clause {max(ws)} words")
        return
    spec = spec_sections(core)
    rs = rules(spec)
    clauses = sorted(rs.values(), reverse=True)
    accept = len(list((ROOT / "tests" / "corpus" / "accept").glob("*.w")))
    reject = len(list((ROOT / "tests" / "corpus" / "reject").glob("*.w")))
    checker = loc(sorted((ROOT / "src" / "check").rglob("*.rs")))
    interp = loc([ROOT / "src" / "interp.rs", *sorted((ROOT / "src" / "interp").rglob("*.rs"))])
    decisions_md = decisions_text()
    total, holes = decisions(decisions_md)
    theorems, sorries = lean()
    words = {r: ws for r, ws in rule_words(spec).items() if ws}
    eqs = {r: sum(ws) / CLAUSE_WORDS for r, ws in words.items()}
    owed = owed_attempts(decisions_md)
    grown = size_owed(eqs, decisions_md)
    m = {
        "commit": commit,
        "rules": len(rs),
        "clauses": sum(clauses),
        "max clauses": clauses[0] if clauses else 0,
        "rules > 20 clauses": sum(1 for c in clauses if c > 20),
        "longest sentence": longest_sentence(spec),
        "core.md lines": len(core.splitlines()),
        "checker LOC": checker,
        "interp LOC": interp,
        "accept": accept,
        "reject": reject,
        "decisions": total,
        "hole decisions": holes,
        "Lean theorems": theorems,
        "sorry": sorries,
        "rule words": sum(sum(ws) for ws in words.values()),
        "max clause-eq": round(max(eqs.values(), default=0)),
        "rules > 20 clause-eq": sum(1 for e in eqs.values() if e > SIZE_CEILING),
        "longest clause": max((max(ws) for ws in words.values()), default=0),
        "rules with 3+ holes": len(owed),
        "rules owed by size": len(grown),
    }
    if "--row" in sys.argv:
        print("| " + " | ".join(str(v) for v in m.values()) + " |")
    elif "--header" in sys.argv:
        print("| " + " | ".join(m) + " |")
        print("|" + "---|" * len(m))
    else:
        for k, v in m.items():
            print(f"{k:>20}: {v}")
        print("\nlargest rules (clauses):")
        for name, c in sorted(rs.items(), key=lambda kv: -kv[1])[:10]:
            print(f"{c:>5}  {name}")
        # The ten largest, and every rule past the ceiling below them: a top ten alone hid
        # R-HandOut at 20.9 (round r5160).
        past = sum(1 for e in eqs.values() if e > SIZE_CEILING)
        print(f"\nlargest rules, the ten largest and every one past {SIZE_CEILING} (clause-equivalents: words / {CLAUSE_WORDS}; process.md §2.3):")
        print("  eq.  clauses  words  longest clause  rule")
        for name, e in sorted(eqs.items(), key=lambda kv: -kv[1])[: max(10, past)]:
            ws = words[name]
            print(f"{e:>5.1f}  {len(ws):>7}  {sum(ws):>5}  {max(ws):>14}  {name}")
        print("\nrules with 3+ holes no §2.3 attempt of theirs cleared (process.md §2.3):")
        for name, (att, ns) in sorted(owed.items(), key=lambda kv: (-len(kv[1][1]), kv[0])):
            since = f"last attempt {att}" if att else "no attempt"
            print(f"{len(ns):>5}  {name} ({since}): {', '.join(map(str, ns))}")
        closed = closures(decisions_md)
        holes_closed = {h for hs, _ in closed.values() for h in hs}
        rows = sum(r for _, r in closed.values())
        print(f"\ndecisions that close a class (`**Closes:**`, process.md §1 item 5): {len(closed)}, closing"
              f" {len(holes_closed)} hole and finding decisions and {rows} matrix rows")
        for n, (hs, r) in sorted(closed.items()):
            print(f"{n:>5}  {', '.join(map(str, hs))}" + (f"; {r} matrix rows" if r else ""))
        print(f"\nrules past {SIZE_CEILING} clause-eq with no attempt, or grown {SIZE_GROWTH}+ since their last (process.md §2.3):")
        for name, (att, base) in sorted(grown.items(), key=lambda kv: -eqs[kv[0]]):
            since = f"{base:.1f} at {att}" if att else "no attempt"
            print(f"{eqs[name]:>5.1f}  {name} ({since})")
        cover = model_coverage(set(rs))
        outside = sorted(((n, r) for r, (n, k) in cover.items() if k == 0), reverse=True)
        print(f"\nrules no reject case inside the model's fragment decides ({len(outside)} of {len(cover)} with reject cases; model/inside.txt):")
        for n, name in outside:
            print(f"{n:>5}  {name}")


if __name__ == "__main__":
    try:
        main()
    except LogError as e:
        sys.exit(f"metrics: {e}")
