#!/usr/bin/env bash
# `scripts/harness.py`'s refusals on planted faults (under a second). The line budget: over each
# budgeted file (docs/commands.md, docs/debugging.md) a line at the budget passes and one a character
# over it is named with the fix. Rule 25's `host`: btrfs metadata over 95 percent refuses with rule 25
# and the two commands, at or under it passes, and off btrfs or without the tool it says it skipped
# and passes. Rule 45's `cores`: lists of whole physical cores, a skipped cpu's core left out, and
# `--check` naming a list that splits a core. The
# rule markers: a `Judgement:` whose point of use is missing or does not cite the rule is a finding
# and stays owed; one that holds is settled; an evidence section naming no rule, a repeated one, and
# a rule pointing at a section that is not there are findings.
set -euo pipefail
cd "$(dirname "$0")"
python3 - <<'EOF'
import sys
import harness

def fail(msg):
    print(f"harness_test: {msg}", file=sys.stderr)
    sys.exit(1)

if set(harness.LINE_BUDGETS) != {"docs/commands.md", "docs/debugging.md"}:
    fail(f"the line budget covers {sorted(harness.LINE_BUDGETS)}")
for path, budget in harness.LINE_BUDGETS.items():
    text = (harness.ROOT / path).read_text()
    lines = text.count("\n")
    at = harness.line_budget(path, text + "x" * budget + "\n", budget)
    if at:
        fail(f"{path}: a line at the budget was refused: {at}")
    over = harness.line_budget(path, text + "x" * (budget + 1) + "\n", budget)
    if not any(p.startswith(f"{path}:{lines + 1}: {budget + 1} characters") and "split the row: one clause per line" in p
               for p in over):
        fail(f"{path}: a line over the budget was not named with its fix: {over}")

# Rule 25: `host`.
df = lambda used: ("Data, single: total=1.16TiB, used=864.45GiB\nSystem, DUP: total=8.00MiB, used=160.00KiB\n"
                   f"Metadata, DUP: total=37.50GiB, used={used}GiB\nGlobalReserve, single: total=512.00MiB, used=0.00B\n")
lines, ok = harness.host_report(20, "btrfs", df("36.10"), "/w")
if ok or not any("rule 25" in l and "git worktree list" in l and "git worktree remove <path>" in l for l in lines):
    fail(f"btrfs metadata at 96% was not refused with rule 25 and its commands: {lines}")
if "host: 20 worktree(s) (`git worktree list`)" not in lines or not any("36.1 of 37.5 GiB used (96%)" in l for l in lines):
    fail(f"host did not print the worktree count and metadata used of total: {lines}")
lines, ok = harness.host_report(20, "btrfs", df("35.60"), "/w")
if not ok or any("rule 25" in l for l in lines):
    fail(f"btrfs metadata at 95% was refused: {lines}")
for fstype, text in (("ext2/ext3", ""), ("btrfs", "no `btrfs` tool on PATH")):
    lines, ok = harness.host_report(3, fstype, text, "/w")
    if not ok or not any("skipped" in l for l in lines):
        fail(f"{fstype} with {text!r} did not skip and pass: {lines}")

# Rule 45: `cores`.
lscpu = "CPU CORE\n" + "".join(f"{c} {c % 4}\n" for c in range(8)) + "8 -\n"
got = harness.core_lists(lscpu, 2)
if got != ["0-1,4-5", "2-3,6-7"]:
    fail(f"cores 2 over cpus N and N+4 per core gave {got}")
got = harness.core_lists(lscpu, 1, harness.parse_cpus("5,2"))
if got != ["0,4", "3,7"]:
    fail(f"cores 1 --skip 5,2 gave {got}: a skipped cpu's whole core leaves")
got = harness.split_cores(lscpu, harness.parse_cpus("0-1,5,6"))
if got != [({0}, {4}), ({6}, {2})] or harness.split_cores(lscpu, harness.parse_cpus("0,4")):
    fail(f"cores --check 0-1,5,6 gave {got}: each split core, and no finding on a whole one")
rows = [("A", "0,4")]
got = harness.ledger_take(lscpu, rows, "B", 2)
if got != "1-2,5-6":
    fail(f"cores --take B 2 beside A on 0,4 gave {got}: the first two whole cores A does not hold")
for name, n, why in (("A", 1, "already holds"), ("C", 4, "fewer than 4")):
    try:
        fail(f"cores --take {name} {n} beside A gave {harness.ledger_take(lscpu, rows, name, n)}")
    except harness.LedgerError as e:
        if why not in str(e):
            fail(f"cores --take {name} {n} refused with {e}")
if harness.ledger_free(rows + [("B", got)], "A") != [("B", got)] or harness.ledger_rows("A\t0,4\nB\t1-2,5-6\n") != rows + [("B", got)]:
    fail("cores --free A did not leave B's row, or the ledger's text did not read back")

# The rule markers and the evidence file, over a planted point-of-use file.
import tempfile
from pathlib import Path
with tempfile.TemporaryDirectory() as d:
    root = Path(d)
    (root / "docs/agent").mkdir(parents=True)
    (root / "docs/agent/rules.md").write_text("1. A. Judgement: taste; at: use.md.\n2. B. Enforced: x.\n")
    (root / "use.md").write_text("as rules 1, 7 say\n")
    if harness.judgement_problem(1, "A. Judgement: taste; at: use.md.", root) or not harness.settled(1, "A. Judgement: taste; at: use.md.", root):
        fail("a Judgement marker whose file cites the rule was not settled")
    for text, want in (("A. Judgement: taste; at: gone.md.", "does not exist"),
                       ("A. Judgement: taste; at: use.md.", "does not cite rule 3"),
                       ("A. Judgement: taste.", "without `; at: <file>`")):
        rule = 3 if "use.md" in text else 1
        why = harness.judgement_problem(rule, text, root)
        if not why or want not in why or harness.settled(rule, text, root):
            fail(f"rule {rule} `{text}` was not refused ({want}): {why}")
    rules = {1: "A (evidence: rules-evidence.md). Judgement: taste; at: use.md.", 2: "B (evidence: rules-evidence.md). Enforced: x."}
    got = harness.rule_findings(rules, "# Evidence\n\n## rule 1\n\nr1.\n\n## rule 9\n\n## rule 1\n\n## notes\n", root)
    for want in ("rule 9 is not in", "a second `## rule 1`", "a section is `## rule N`", "rule 2 points to"):
        if not any(want in p for p in got):
            fail(f"the evidence file's fault `{want}` was not found: {got}")
    if harness.rule_findings(rules, "## rule 1\n\nr1.\n\n## rule 2\n\nr2.\n", root):
        fail("a sound evidence file was refused")

# A public test reading a path the private repository links in (round r10072's bind fixture).
roots = ["spikes", "local", "docs/research", "AGENTS.md"]
src = ('let w = concat!(env!("CARGO_MANIFEST_DIR"), "/spikes/ffi/wrong.w");\n'
       '// spikes/ffi/wrong.w in a comment\n'
       'let k = "local"; let d = "docs/research/x.md"; let a = "src/check/AGENTS.md";\n'
       'let t = "tests/native/bind_wrong.w"; // "spikes/x"\n')
got = harness.private_names(roots, "t.rs", src)
if [p.split(": names ")[0] + " " + p.split("`")[1] for p in got] != ["t.rs:1 spikes", "t.rs:3 docs/research", "t.rs:3 AGENTS.md"]:
    fail(f"private_names: {got}")
EOF
echo "harness_test: ok"
