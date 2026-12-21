#!/usr/bin/env python3
"""The agent harness's checks (docs/agent/loop.md "Checks").

  harness.py lint          budgets, line budgets, dead paths, routing, rule numbers and markers, the rules'
                           evidence file, retrospective shape, decision log, corpus sweeps the mutation pass
                           would run, docs/guarantees.md's numbers and theorems (scripts/guarantees.py);
                           exit 1 on a finding
  harness.py owed <base>   Close's report: co-change candidates since <base>, rules owed a check
  harness.py rules         sessions citing each standing rule in their failures
  harness.py host [--gate] worktrees, and btrfs metadata used of total (rule 25); --gate exits 1 above
                           HOST_METADATA_MAX percent
  harness.py cores <n> [--skip <cpu-list>]
                           `taskset -c` lists of n whole physical cores each (rule 45)
  harness.py cores --check <cpu-list>
                           exit 1 when the list holds part of a physical core (rule 45)
  harness.py cores --take <name> <n> --ledger <file>
                           n whole physical cores no holder of the round's ledger has, recorded for <name>
  harness.py cores --free <name> --ledger <file> | cores --held --ledger <file>
                           give <name>'s cores back; list the holders (rule 45)
"""
import fnmatch
import re
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path

from guarantees import findings as guarantee_findings
from metrics import LogError, decision_files, decisions_text, owed_attempts
from records import placeholder_findings

ROOT = Path(__file__).resolve().parent.parent
NESTED_MAX_WORDS = 1500
# (path, max lines or None, max words): docs/agent/loop.md "The knowledge graph".
BUDGETS = [
    (".omp/RULES.md", None, 300),
    ("AGENTS.md", 160, 2500),
    ("docs/status.md", None, 1500),
    ("docs/agent/rules.md", None, 4000),
]
# docs/decisions.md stays small enough for the edit tool to address (round r6700); older entries
# move verbatim to parts docs/decisions/<first>-<last>.md of at most PART_BYTES each.
LIVE_DECISIONS_BYTES = 400_000
PART_BYTES = 1_000_000
# docs/worklist.md holds only the order of work; what each round built and left is docs/backlog.md, one
# `## L<N>` section per round (decision 7605: 72 KB after the move, budget plus 15%).
WORKLIST_BYTES = 83_000
# Several streams of a round edit these at once; a clause to a source line keeps two streams' edits on
# different lines (docs/backlog.md L24 item 23). The longest line left at the split was 573 characters
# (a table row of one sentence).
LINE_BUDGETS = {"docs/commands.md": 600, "docs/debugging.md": 600}
# Tiers 0–3 whose repo paths must exist; nested AGENTS.md files are added from the tree.
PATH_CHECKED = [
    ".omp/RULES.md", "AGENTS.md", "docs/status.md", "docs/architecture.md", "docs/commands.md",
    "docs/concepts.md", "docs/debugging.md", "docs/agent/loop.md", "docs/agent/rules.md",
    ".agents/skills/session-close/SKILL.md",
]
OWED_SESSIONS = 3
# A rule no check can decide ends `Judgement: <why>; at: <file>`, the file the rule is applied from,
# which must cite it (`rule 38`); `owed` passes such a rule as it passes an `Enforced:` one.
JUDGEMENT = re.compile(r"Judgement: (.+); at: ([^\s;]+?)\.?$")
# Tier 4: each rule's evidence narrative, one `## rule N` section a rule (docs/agent/loop.md).
RULES_EVIDENCE = "docs/agent/rules-evidence.md"
# Round r9200's ENOSPC came at 36.1 of 37.5 GiB of btrfs metadata (96%; rule 25).
HOST_METADATA_MAX = 95
# Claude Code reads tier 0 and the skill through these links (docs/research/agent-harness.md, finding 9).
CLAUDE_LINKS = {
    ".claude/rules/weir-agents.md": ".omp/RULES.md",
    ".claude/skills/session-close": ".agents/skills/session-close",
}
PATH_TOKEN = re.compile(
    r"(?<![\w./~$-])((?:src|docs|tests|model|scripts|std|examples|bench|fuzz|playground|editors|spikes|mutants"
    r"|\.cargo|\.omp|\.agents|\.claude)(?:/[\w.@-]+)+/?|justfile|Cargo\.toml)")
# The mutation pass (mutants/src/compile.rs `TARGETS`) skips `sweep` modules; a corpus loop elsewhere in a target
# it runs is a sweep it would run per mutant (decisions 4571, 4753). These targets' tests are the
# corpus, so their loops are the point: the surface cases and the formatter's run over them pin
# src/surface since the pass examines it (decision 4877).
CORPUS_TARGETS = {"corpus", "spec", "examples", "surface", "fmt", "fixes"}
CORPUS_LOOP = re.compile(
    r"common::(?:programs|case_files\w*|example_files|surface_example_files)\(|load_seeds\(|collect_files\(")


def ls_files(root):
    out = subprocess.run(["git", "-C", str(root), "ls-files", "--cached", "--others", "--exclude-standard"],
                         capture_output=True, text=True, check=True).stdout
    return out.splitlines()


def files():
    """Tracked and untracked-but-not-ignored files, so a new doc is checked before it is committed, and
    the files of the private records repository its link.sh links into this checkout (AGENTS.md is one)."""
    tree = ls_files(ROOT)
    if (ROOT / "AGENTS.md").is_symlink():
        tree += ls_files((ROOT / "AGENTS.md").resolve().parent)
    return [f for f in tree if (ROOT / f).exists()]


def nested_agents(tree):
    return sorted(f for f in tree if f.endswith("/AGENTS.md"))


def strip_code_blocks(text):
    return re.sub(r"```.*?```", "", text, flags=re.S)


def lint():
    tree = files()
    problems = []
    read = lambda p: (ROOT / p).read_text()
    nested = nested_agents(tree)
    for path, max_lines, max_words in BUDGETS + [(n, None, NESTED_MAX_WORDS) for n in nested]:
        if not (ROOT / path).exists():
            problems.append(f"{path}: missing (docs/agent/loop.md tier table)")
            continue
        text = read(path)
        lines, words = text.count("\n"), len(text.split())
        if max_lines and lines > max_lines:
            problems.append(f"{path}: {lines} lines, budget {max_lines}: move content down a tier (docs/agent/loop.md)")
        if words > max_words:
            problems.append(f"{path}: {words} words, budget {max_words}: move content down a tier (docs/agent/loop.md)")
    for path in PATH_CHECKED + nested:
        if not (ROOT / path).exists():
            continue
        for n, line in enumerate(read(path).splitlines(), 1):
            for m in PATH_TOKEN.finditer(line):
                after = line[m.end():m.end() + 1]
                token = m.group(1).rstrip(".")
                # Build outputs exist only once something has built, so a fresh worktree lacks them.
                if (after and after in "*{<…") or any(d in f"/{token}/" for d in ("/target/", "/.lake/")):
                    continue
                if not (ROOT / token).exists():
                    problems.append(f"{path}:{n}: names `{token}`, which does not exist")
    for link, target in CLAUDE_LINKS.items():
        p = ROOT / link
        if not p.is_symlink() or p.resolve() != (ROOT / target).resolve():
            problems.append(f"{link}: must be a symlink to {target}, so Claude Code reads the same file")
    for f in tree:
        if Path(f).name == "CLAUDE.md":
            problems.append(f"{f}: a CLAUDE.md stops Claude Code reading AGENTS.md (docs/research/agent-harness.md, finding 9)")
    root = read("AGENTS.md")
    for n in nested:
        if n not in root:
            problems.append(f"AGENTS.md: does not route to {n} (add it to \"Where to look\")")
    problems += rule_findings(rules_text(), read(RULES_EVIDENCE) if (ROOT / RULES_EVIDENCE).exists() else None, ROOT)
    for title, body in retro_entries():
        for part in ("What went wrong", "Adopted", "Open"):
            if part not in body:
                problems.append(f"docs/retrospectives.md: entry \"{title}\" has no **{part}** part")
    problems += duplicate_proposals(tree)
    problems += tracked_side_files()
    problems += decision_log()
    problems += unskipped_sweeps(tree)
    for path, budget in LINE_BUDGETS.items():
        problems += line_budget(path, read(path), budget)
    problems += private_reads()
    problems += replaced_links()
    problems += worklist_backlog()
    # A closing document's unfilled result (`just records placeholders`; r8600 and r8900 closed with them).
    problems += placeholder_findings(ROOT, [f for f in tree if f.endswith(".md")])
    # docs/guarantees.md's generated numbers, cited theorems and one row per monitor (scripts/guarantees.py).
    problems += guarantee_findings(ROOT)
    for p in problems:
        print(p)
    print(f"harness lint: {len(problems)} finding(s)" if problems else "harness lint: ok")
    return 1 if problems else 0


# Strings of Rust code the public tree builds and tests (`"…"`, skipping `//` comments).
RUST_STRING = re.compile(r'"((?:[^"\\\n]|\\.)*)"')


def private_names(roots, path, text):
    """Lines of the Rust file `path` whose strings name a path under one of the private repository's link roots."""
    found = []
    for n, line in enumerate(text.splitlines(), 1):
        code = "" if line.lstrip().startswith("//") else line.split("//", 1)[0]
        for s in RUST_STRING.findall(code):
            for r in roots:
                # A one-word root (`local`, `spikes`) counts only as a directory, so prose like "local" passes.
                tail = "/" if "/" not in r and "." not in r else "(?:/|$)"
                if re.search(rf"(?:^|/){re.escape(r)}{tail}", s):
                    found.append(f"{path}:{n}: names `{r}`, a path linked in from the private repository "
                                 "(weir-dev links.txt); a public clone has none: move the file into the public tree")
    return found


def private_reads():
    """A public source or test naming a path that link.sh links in from the private repository: a public clone
    has no such file, so its build or test fails there (tests/native/bind.rs read spikes/ffi/wrong.w, round
    r10072). Runs only where the private repository is linked (its links.txt names the roots)."""
    agents = ROOT / "AGENTS.md"
    links = agents.resolve().parent / "links.txt" if agents.is_symlink() else None
    if not links or not links.exists():
        return []
    roots = [r.strip().rstrip("/") for r in links.read_text().splitlines() if r.strip()]
    return [p for f in ls_files(ROOT) if f.endswith(".rs") and (ROOT / f).exists()
            for p in private_names(roots, f, (ROOT / f).read_text())]


def replaced_links():
    """A path link.sh links in that is a file or directory of its own here: an in-place rewrite (`sed -i`, a
    write to a temporary then a rename) replaced the link, so edits since never reached the private repository
    (docs/backlog.md, rounds r12172 to r12409)."""
    agents = ROOT / "AGENTS.md"
    links = agents.resolve().parent / "links.txt" if agents.is_symlink() else None
    if not links or not links.exists():
        return []
    paths = [r.strip().rstrip("/") for r in links.read_text().splitlines() if r.strip() and not r.startswith("#")]
    return [f"{p}: not a link into the private repository (weir-dev links.txt): copy it over that repository's "
            "file, delete it here, and run link.sh" for p in paths if (ROOT / p).exists() and not (ROOT / p).is_symlink()]


def line_budget(path, text, budget):
    """Lines of `path` longer than `budget` characters."""
    return [f"{path}:{n}: {len(line)} characters, budget {budget}: split the row: one clause per line, "
            "detail in the row's subsection (a paragraph or bullet: one sentence per line)"
            for n, line in enumerate(text.splitlines(), 1) if len(line) > budget]


def worklist_backlog():
    """docs/worklist.md under its budget; docs/backlog.md present, each `## L<N>` number once."""
    problems = []
    size = len((ROOT / "docs/worklist.md").read_bytes())
    if size > WORKLIST_BYTES:
        problems.append(f"docs/worklist.md: {size} bytes, budget {WORKLIST_BYTES}: a round's leftovers go to "
                        "docs/backlog.md as a `## L<N>` section, indexed by one line in worklist.md")
    backlog = ROOT / "docs/backlog.md"
    if not backlog.exists():
        return problems + ["docs/backlog.md: missing (docs/agent/loop.md tier table)"]
    numbers = re.findall(r"^## L(\d+)\b", backlog.read_text(), re.M)
    dup = sorted({x for x in numbers if numbers.count(x) > 1}, key=int)
    if dup:
        problems.append(f"docs/backlog.md: `## L<N>` numbers repeat: {', '.join(dup)}")
    return problems


def duplicate_proposals(tree):
    """A decision or design-decision number two streams' side files both propose (rule 7)."""
    seen = {}
    for f in sorted(t for t in tree if re.fullmatch(r"proposed-decisions-[^/]+\.md", t)):
        body = (ROOT / f).read_text().split("## For the integrator")[0]
        for n in re.findall(r"^(\d+)\. ", body, re.M):
            seen.setdefault(int(n), []).append(f)
    return [f"{', '.join(fs)}: both propose number {n}; renumber one from its stream's range (rule 7)"
            for n, fs in sorted(seen.items()) if len(fs) > 1]


def tracked_side_files():
    """A side file committed in the public tree: it would ship with the public repository; it stays untracked and
    the integrator archives it in weir-dev (docs/agent/contract.md "Shared records")."""
    out = subprocess.run(["git", "-C", str(ROOT), "ls-files", "--cached", "proposed-decisions-*.md"],
                         capture_output=True, text=True, check=True).stdout.split()
    return [f"{f}: a side file is committed in the public tree; `git rm --cached` it and keep it untracked "
            "(docs/agent/contract.md \"Shared records\")" for f in out]


def decision_log():
    """The decision log's budgets, and its numbers unique and ascending from part to part to the
    live file, each part named for its first and largest number (rule 7); and every entry's
    `**Holes examined:**` and `**Closes:**` lists readable by scripts/metrics.py. Numbers below 100
    are an entry's inner lists, except at the head of the first part."""
    problems, seen, prev = [], Counter(), 0
    try:
        owed_attempts(decisions_text())
    except LogError as e:
        problems.append(f"docs/decisions: {e}")
    files = decision_files()
    for path in files:
        rel, text = path.relative_to(ROOT), path.read_text()
        live = path == files[-1]
        size, budget = len(text.encode()), LIVE_DECISIONS_BYTES if live else PART_BYTES
        if size > budget:
            problems.append(f"{rel}: {size} bytes, budget {budget}: " + (
                "move its oldest numbered entries verbatim to a new part docs/decisions/<first>-<last>.md"
                if live else "split it in two parts"))
        numbers = [int(n) for n in re.findall(r"^(\d{3,})\. \*", text, re.M)]
        seen.update(numbers)
        if numbers and min(numbers) <= prev:
            problems.append(f"{rel}: decision {min(numbers)} is not above {prev}, the previous part's largest")
        if not live:
            first = re.search(r"^(\d+)\. \*", text, re.M)
            want = f"{first.group(1)}-{max(numbers)}" if first and numbers else None
            if path.stem != want:
                problems.append(f"{rel}: holds decisions {want}, so is named {want}.md")
        prev = max(numbers, default=prev)
    return problems + [
        f"decision {n} appears {c} times in docs/decisions.md and docs/decisions/; renumber the later one"
        " above the last number on master (rule 7)" for n, c in sorted(seen.items()) if c > 1]


def unskipped_sweeps(tree):
    """Corpus loops in a target the mutation pass runs, outside a `sweep.rs` it skips."""
    compile_rs = (ROOT / "mutants/src/compile.rs").read_text()
    listed = re.search(r"^pub const TARGETS: &\[Target\] = &\[(.*?)\];", compile_rs, re.S | re.M).group(1)
    # A target scoped to a directory (`only_for`, `native`) runs only for mutants there, whose
    # kills are its differentials' corpus loops (decision 9100): only every pass's targets count.
    names = re.findall(r'every\("([^"]+)"\)', listed)
    lib = "lib" in names
    targets = [t for t in names if t != "lib" and t not in CORPUS_TARGETS]
    run = lambda f: (lib and f.startswith("src/")) or any(
        f == f"tests/{t}.rs" or f.startswith(f"tests/{t}/") for t in targets)
    out = [] if 'const SKIP: &str = "sweep::";' in (ROOT / "mutants/src/suite.rs").read_text() else [
        "mutants/src/suite.rs: the pass must skip `sweep::` (`SKIP`, decision 4753)"]
    for f in tree:
        if not f.endswith(".rs") or Path(f).name == "sweep.rs" or not run(f):
            continue
        for n, line in enumerate((ROOT / f).read_text().splitlines(), 1):
            if CORPUS_LOOP.search(line):
                out.append(f"{f}:{n}: a corpus loop the mutation pass runs per mutant: move the test into "
                           f"its target's `sweep` module (`sweep.rs`), which weir-mutants skips (decision 4753)")
    return out


def retro_entries():
    text = (ROOT / "docs/retrospectives.md").read_text()
    parts = re.split(r"^## (\d{4}-\d\d-\d\d.*)$", text, flags=re.M)
    return list(zip(parts[1::2], parts[2::2]))


def cited_rules(text):
    """Rule numbers in `rule 5`, `rules 5, 20`, `rules 9 and 11`, `rules 19–22`."""
    out = set()
    for m in re.finditer(r"\brules? (\d+(?:\s*(?:,|and|–|-)\s*\d+)*)", text):
        nums = re.split(r"\s*(?:,|and)\s*", m.group(1))
        for x in nums:
            if re.search(r"[–-]", x):
                a, b = map(int, re.split(r"\s*[–-]\s*", x))
                out.update(range(a, b + 1))
            else:
                out.add(int(x))
    return out


def rule_sessions():
    counts = {}
    for title, body in retro_entries():
        went_wrong = re.split(r"\*\*Adopted", body)[0]
        for r in cited_rules(went_wrong):
            counts.setdefault(r, []).append(title.split(":")[0])
    return counts


def rules_text(text=None):
    """Each rule's line by number; the last of a repeated number (lint names the repeat)."""
    if text is None:
        text = (ROOT / "docs/agent/rules.md").read_text()
    return {int(n): t for n, t in re.findall(r"^(\d+)\. (.*)$", text, re.M)}


def judgement_problem(rule, text, root=ROOT):
    """Why rule `rule`'s `Judgement: <why>; at: <file>` does not hold, or None (none, or it holds)."""
    m = JUDGEMENT.search(text)
    if not m:
        return "`Judgement:` without `; at: <file>` at the rule's end" if "Judgement:" in text else None
    path = m.group(2)
    if not (root / path).is_file():
        return f"`Judgement: …; at: {path}` names a file that does not exist"
    if rule not in cited_rules((root / path).read_text()):
        return f"`Judgement: …; at: {path}`, which does not cite rule {rule}: cite it where it is applied"
    return None


def settled(rule, text, root=ROOT):
    """Owed no check: it ends in `Enforced:`, or in a `Judgement:` whose point of use cites it."""
    return "Enforced:" in text or (JUDGEMENT.search(text) is not None and judgement_problem(rule, text, root) is None)


def rule_findings(rules, evidence, root=ROOT):
    """Rule numbers unique, every `Judgement:` marker holding, and the evidence file's sections each
    naming an existing rule once, with a section for every rule that points there."""
    problems = []
    numbers = re.findall(r"^(\d+)\. ", (root / "docs/agent/rules.md").read_text(), re.M)
    dup = sorted({x for x in numbers if numbers.count(x) > 1}, key=int)
    if dup:
        problems.append(f"docs/agent/rules.md: rule numbers repeat: {', '.join(dup)}")
    for r, t in sorted(rules.items()):
        why = judgement_problem(r, t, root)
        if why:
            problems.append(f"docs/agent/rules.md: rule {r}: {why}")
    if evidence is None:
        return problems + [f"{RULES_EVIDENCE}: missing (docs/agent/loop.md tier table)"]
    sections = []
    for n, line in enumerate(evidence.splitlines(), 1):
        if line.startswith("## "):
            m = re.fullmatch(r"## rule (\d+)", line)
            if not m:
                problems.append(f"{RULES_EVIDENCE}:{n}: `{line}`: a section is `## rule N`")
            elif int(m.group(1)) not in rules:
                problems.append(f"{RULES_EVIDENCE}:{n}: rule {m.group(1)} is not in docs/agent/rules.md")
            elif int(m.group(1)) in sections:
                problems.append(f"{RULES_EVIDENCE}:{n}: a second `## rule {m.group(1)}`")
            else:
                sections.append(int(m.group(1)))
    for r, t in sorted(rules.items()):
        if "(evidence: rules-evidence.md)" in t and r not in sections:
            problems.append(f"docs/agent/rules.md: rule {r} points to {RULES_EVIDENCE}, which has no `## rule {r}`")
    return problems


def owed_rules():
    text = rules_text()
    return [(r, s) for r, s in sorted(rule_sessions().items())
            if len(s) >= OWED_SESSIONS and r in text and not settled(r, text[r])]


def rules():
    text = rules_text()
    for r, sessions in sorted(rule_sessions().items(), key=lambda kv: (-len(kv[1]), kv[0])):
        t = text.get(r, "")
        mark = " (enforced)" if "Enforced:" in t else " (judgement)" if settled(r, t) else ""
        print(f"rule {r:>2}: {len(sessions)} session(s){mark}: {', '.join(sessions)}")
    return 0


UNITS = {"B": 1, "KiB": 2**10, "MiB": 2**20, "GiB": 2**30, "TiB": 2**40, "PiB": 2**50}


def btrfs_metadata(df_text):
    """(used, total) bytes of the `Metadata` line of `btrfs filesystem df`, or None."""
    m = re.search(r"^Metadata, [^:]*: total=([\d.]+)(\w+), used=([\d.]+)(\w+)", df_text, re.M)
    if not m or m.group(2) not in UNITS or m.group(4) not in UNITS:
        return None
    return float(m.group(3)) * UNITS[m.group(4)], float(m.group(1)) * UNITS[m.group(2)]


def host_report(worktrees, fstype, df_text, where):
    """The lines `host` prints, and whether a full build may start (rule 25). `df_text` is
    `btrfs filesystem df`'s output, or why it could not run."""
    lines = [f"host: {worktrees} worktree(s) (`git worktree list`)"]
    if fstype != "btrfs":
        return lines + [f"host: {where} is on {fstype}, not btrfs: metadata check skipped"], True
    use = btrfs_metadata(df_text)
    if use is None:
        return lines + [f"host: btrfs metadata check skipped ({df_text.strip().splitlines()[0] if df_text.strip() else 'no output'})"], True
    used, total = use
    pct = 100 * used / total
    lines.append(f"host: btrfs metadata {used / 2**30:.1f} of {total / 2**30:.1f} GiB used ({pct:.0f}%) on {where}")
    if pct <= HOST_METADATA_MAX:
        return lines, True
    return lines + [
        f"host: btrfs metadata is above {HOST_METADATA_MAX}%, where a full build fails with ENOSPC whatever `df` says"
        " (rule 25, docs/agent/rules.md; round r9200 at 36.1 of 37.5 GiB). Run `git worktree list`, then"
        " `git worktree remove <path>` (never `--force`) for each worktree whose branch landed, and start again."], False


def host(argv):
    tree = subprocess.run(["git", "-C", str(ROOT), "worktree", "list", "--porcelain"],
                          capture_output=True, text=True, check=True).stdout
    worktrees = sum(1 for line in tree.splitlines() if line.startswith("worktree "))
    fstype = subprocess.run(["stat", "-f", "-c", "%T", str(ROOT)], capture_output=True, text=True).stdout.strip()
    df_text = ""
    if fstype == "btrfs":
        if not shutil.which("btrfs"):
            df_text = "no `btrfs` tool on PATH"
        else:
            df = subprocess.run(["btrfs", "filesystem", "df", str(ROOT)], capture_output=True, text=True)
            df_text = df.stdout if df.returncode == 0 else f"`btrfs filesystem df` failed: {df.stderr.strip()}"
    lines, ok = host_report(worktrees, fstype, df_text, ROOT)
    print("\n".join(lines))
    return 0 if ok or "--gate" not in argv else 1


def parse_cpus(text):
    """`0-3,16` as a set of cpu numbers."""
    out = set()
    for part in filter(None, text.split(",")):
        a, _, b = part.partition("-")
        out.update(range(int(a), int(b or a) + 1))
    return out


def cpu_list(cpus):
    """A sorted set of cpu numbers as `taskset -c` takes it, runs joined: `0-1,16-17`."""
    runs = []
    for c in sorted(cpus):
        if runs and c == runs[-1][1] + 1:
            runs[-1][1] = c
        else:
            runs.append([c, c])
    return ",".join(str(a) if a == b else f"{a}-{b}" for a, b in runs)


def physical_cores(lscpu_text):
    """Each physical core's cpus, from `lscpu -e=CPU,CORE` (an offline cpu's `-` core is left out)."""
    cores = {}
    for line in lscpu_text.splitlines():
        f = line.split()
        if len(f) >= 2 and f[0].isdigit() and f[1].isdigit():
            cores.setdefault(int(f[1]), set()).add(int(f[0]))
    return [cores[c] for c in sorted(cores)]


def core_lists(lscpu_text, n, skip=frozenset()):
    """Lists of `n` whole physical cores each, leaving out every core one of whose cpus is in `skip`
    (rule 45: cpus of one core halve each other)."""
    free = sorted((c for c in physical_cores(lscpu_text) if not c & skip), key=min)
    return [cpu_list(set().union(*free[i:i + n])) for i in range(0, len(free) - n + 1, n)]


def split_cores(lscpu_text, cpus):
    """The cores of which `cpus` holds some cpus but not all, as (held, missing) pairs."""
    return [(c & cpus, c - cpus) for c in physical_cores(lscpu_text) if c & cpus and c - cpus]


class LedgerError(Exception):
    """Why a cores ledger cannot give what was asked."""


def ledger_rows(text):
    """A cores ledger's holders in order, `name<TAB>cpu-list` a line: who runs on which cpus."""
    return [tuple(line.split("\t", 1)) for line in text.splitlines() if "\t" in line]


def ledger_take(lscpu_text, rows, name, n):
    """The cpu list of `n` whole physical cores no holder in `rows` has, for `name` (rule 45: an
    integrator's memory of who runs where failed in five sessions)."""
    held = dict(rows)
    if name in held:
        raise LedgerError(f"{name} already holds {held[name]}: `cores --free {name}` first")
    taken = set().union(*map(parse_cpus, held.values())) if held else set()
    lists = core_lists(lscpu_text, n, taken)
    if not lists:
        raise LedgerError(f"fewer than {n} whole physical cores are free of the ledger's {len(held)} holder(s)")
    return lists[0]


def ledger_free(rows, name):
    """`rows` without `name`'s."""
    if name not in dict(rows):
        raise LedgerError(f"{name} holds nothing in the ledger")
    return [r for r in rows if r[0] != name]


def cores_ledger(argv, lscpu):
    """`cores --take|--free|--held … --ledger <file>`: the round's record of who holds which cpus."""
    usage = "usage: harness.py cores --take <name> <n> | --free <name> | --held, each with --ledger <file>"
    if len(argv) < 3 or argv[-2] != "--ledger":
        print(usage, file=sys.stderr)
        return 2
    path, op = Path(argv[-1]), argv[:-2]
    rows = ledger_rows(path.read_text()) if path.exists() else []
    try:
        if op == ["--held"]:
            pass
        elif len(op) == 2 and op[0] == "--free":
            rows = ledger_free(rows, op[1])
        elif len(op) == 3 and op[0] == "--take" and op[2].isdigit() and int(op[2]) >= 1:
            cpus = ledger_take(lscpu(), rows, op[1], int(op[2]))
            rows.append((op[1], cpus))
            print(f"taskset -c {cpus}")
        else:
            print(usage, file=sys.stderr)
            return 2
    except LedgerError as e:
        print(f"cores: {e} ({path})", file=sys.stderr)
        return 1
    if op == ["--held"]:
        for name, cpus in rows:
            print(f"{name}\t{cpus}")
    else:
        path.write_text("".join(f"{name}\t{cpus}\n" for name, cpus in rows))
    return 0


def cores(argv):
    lscpu = lambda: subprocess.run(["lscpu", "-e=CPU,CORE"], capture_output=True, text=True, check=True).stdout
    if argv[:1] in (["--take"], ["--free"], ["--held"]):
        return cores_ledger(argv, lscpu)
    if len(argv) == 2 and argv[0] == "--check":
        split = split_cores(lscpu(), parse_cpus(argv[1]))
        for held, missing in split:
            print(f"cores: {argv[1]} holds cpu {cpu_list(held)} without {cpu_list(missing)} of the same physical core,"
                  " so two streams there halve each other (rule 45, docs/agent/rules.md); take lists from"
                  " `python3 scripts/harness.py cores <n>`", file=sys.stderr)
        return 1 if split else 0
    if not argv or not argv[0].isdigit() or int(argv[0]) < 1 or (argv[1:] and (len(argv) != 3 or argv[1] != "--skip")):
        print("usage: harness.py cores <n> [--skip <cpu-list>] | cores --check <cpu-list>", file=sys.stderr)
        return 2
    n = int(argv[0])
    skip = parse_cpus(argv[2]) if len(argv) == 3 else set()
    lists = core_lists(lscpu(), n, skip)
    if not lists:
        print(f"cores: fewer than {n} whole physical cores free (lscpu -e=CPU,CORE)", file=sys.stderr)
        return 1
    print(f"cores: {len(lists)} list(s) of {n} whole physical core(s) each (lscpu -e=CPU,CORE; rule 45)")
    for cpus in lists:
        print(f"taskset -c {cpus}")
    return 0


def co_change_table():
    text = (ROOT / "docs/agent/loop.md").read_text()
    section = text.split("### Co-change table", 1)[1].split("\n## ", 1)[0]
    rows = []
    for line in section.splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) != 2 or not cells[0].startswith("`"):
            continue
        added = cells[0].endswith("(added)")
        rows.append((re.findall(r"`([^`]+)`", cells[0]), added, re.findall(r"`([^`]+)`", cells[1])))
    return rows


def matches(path, glob):
    return fnmatch.fnmatchcase(path, glob) or (glob.endswith("/**") and path.startswith(glob[:-2]))


def owed(base):
    diff = subprocess.run(["git", "-C", str(ROOT), "diff", "--name-status", base],
                          capture_output=True, text=True, check=True).stdout
    changed = {}
    for line in diff.splitlines():
        status, *paths = line.split("\t")
        changed[paths[-1]] = status[0]
    untracked = subprocess.run(["git", "-C", str(ROOT), "ls-files", "--others", "--exclude-standard"],
                               capture_output=True, text=True, check=True).stdout.split()
    changed.update({p: "A" for p in untracked})
    print(f"changed since {base}: {len(changed)} file(s)")
    any_owed = False
    for globs, added, wants in co_change_table():
        # A directory's AGENTS.md is the harness itself, not a change that owes the docs beside it.
        hits = [p for p, s in changed.items() if any(matches(p, g) for g in globs)
                and not p.endswith("AGENTS.md") and (not added or s == "A")]
        missing = [w for w in wants if not any(matches(p, w) for p in changed)]
        if hits and missing:
            any_owed = True
            shown = ", ".join(sorted(hits)[:3]) + (", …" if len(hits) > 3 else "")
            print(f"  {shown} → check {', '.join(missing)}")
    if not any_owed:
        print("  every co-change candidate was touched")
    owing = owed_rules()
    print(f"standing rules cited in the failures of {OWED_SESSIONS}+ sessions that end in neither `Enforced:` nor "
          f"`Judgement: …; at: <file>` (docs/agent/loop.md \"Reflect\", level 3): {len(owing)}")
    for r, sessions in owing:
        print(f"  rule {r}: {', '.join(sessions)}")
    return 0


def main(argv):
    if argv[:1] == ["lint"]:
        return lint()
    if argv[:1] == ["owed"] and len(argv) == 2:
        return owed(argv[1])
    if argv[:1] == ["rules"]:
        return rules()
    if argv[:1] == ["host"] and argv[1:] in ([], ["--gate"]):
        return host(argv[1:])
    if argv[:1] == ["cores"]:
        return cores(argv[1:])
    print(__doc__.strip(), file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
