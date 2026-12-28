#!/usr/bin/env bash
# `just records` (scripts/records.py; a second or two) in a scratch repository holding a small decision
# log, a backlog and the three scripts: `next` counts the log and every side file's entries and range;
# `check` names each defect of a side file on its own line; `fold --dry-run` writes nothing; `fold`
# puts the entries in number order, one sentence per line, the backlog items under `## L<N>`, the rest
# in the inbox, writes nothing else, and a second fold changes nothing; past the live file's budget
# the oldest entries move to a part the lint accepts; scripts/metrics.py reads a wrapped entry as the
# one-line entry it was; `placeholders` finds the closing documents' markers.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/records-test.XXXXXX")
trap 'rm -rf "$work"' EXIT
fail() { echo "records_test: $*" >&2; exit 1; }
r=$work/repo
mkdir -p "$r/scripts" "$r/docs/decisions"
cp "$here/scripts/records.py" "$here/scripts/metrics.py" "$here/scripts/harness.py" "$here/scripts/guarantees.py" "$here/scripts/pages.py" "$r/scripts/"
cd "$r"
rec() { python3 scripts/records.py "$@"; }

cat >docs/decisions/100-120.md <<'EOF'
# Decisions 100–120

Numbered entries, moved here verbatim and in order.

100. *R-A × R-B (hole, found by generator).* Old.

120. *R-A, a simplification attempt (src/a.rs; cases).* **Holes examined:** 100. Old.
EOF
cat >docs/decisions.md <<'EOF'
# Log

**Decisions and verdict changes forced by implementation.** Each one names the interaction that forced it.

200. *An old entry (a.rs; A-x).* Its body.
   - a nested list three spaces in, which is no continuation line.

300. *Another (b.rs; R-y).* Body.

**Known gaps.**
- a gap.
EOF
cat >docs/backlog.md <<'EOF'
# Backlog

## L1

- L1. *Round r1.*
  1. *An old item* (stream Old, decision 200): "a step."
EOF
cat >proposed-decisions-Good.md <<'EOF'
# Proposed decisions: Good (round r9)

range: 310-319

## Decisions

310. *R-A × R-C, a borrow kept past a write (hole, found by review) (src/c.rs; R-a-c).* **Closes:** 100. The root cause was a stale loan. It is gone. Checked: `x. Y` stays one sentence.

311. *A wrapped entry (d.rs; A-d).* Its first sentence.
  Its second sentence, on a continuation line.

## For the integrator

The gate ran at abc1234.

### Backlog

- *A drop row that follows the type argument* (310): a row atom `drops(E)`.
- *Coherence that knows `Bytes`* (decision 311): unify no fresh variable with it.

### Known issues

- `r.ok()` on a `Result` holding a `String` is refused.

### Facts dug for

- The std `.iface` files are blessed with a binary that embeds the edit (docs/commands.md).

### Rules that bit

- Rule 41: a brief's claim was not run first.

### Warts met

- *`Buf` has no plain way to push a linear value*: each caller writes its own.
EOF
cat >proposed-decisions-Bad.md <<'EOF'
# Proposed records for Bad

## Decisions

150. *Below the range and the last part (x.rs; y).* Body.

320. *R-D × R-E (hole) (e.rs; R-d-e).* **Closes:** 7379,7690. The integrator should renumber this.

320. *Repeated.* Body.
A second paragraph.

## For the integrator

### Backlog

- a step with no title
EOF
git init -q . && git add -A && git -c user.name=t -c user.email=t commit -qm base

# next: above the log's largest (300), Good's range (310-319) and Bad's numbers (320).
[ "$(rec next)" = 321 ] || fail "next: $(rec next)"
[ "$(rec next 10)" = 321-330 ] || fail "next 10: $(rec next 10)"
git branch -q side && git rm -q proposed-decisions-Good.md proposed-decisions-Bad.md && git -c user.name=t -c user.email=t commit -qm rm
[ "$(rec next)" = 301 ] || fail "next with no side file: $(rec next)"
[ "$(rec next --branch side)" = 321 ] || fail "next --branch: $(rec next --branch side)"
git checkout -q side

# check
out=$(rec check proposed-decisions-Good.md) || fail "check refused Good: $out"
[ "$out" = "records check: ok (1 file(s))" ] || fail "check Good: $out"
if out=$(rec check proposed-decisions-Bad.md); then fail "check passed Bad"; fi
want=(
  "proposed-decisions-Bad.md:1: the first line is not \`# Proposed decisions: <Name> (round r<N>)\`"
  "proposed-decisions-Bad.md: no \`range: NNNN-NNNN\` line"
  "proposed-decisions-Bad.md:10: a line in \`## Decisions\` that is no entry's paragraph"
  "proposed-decisions-Bad.md:7: decision 320: a hole title says who found it"
  "proposed-decisions-Bad.md:7: decision 320: its \`**Closes:**\` list does not parse"
  "proposed-decisions-Bad.md:7: decision 320: an instruction to the integrator inside an entry"
  "proposed-decisions-Bad.md:9: decision 320 is not above the entry before it, 320"
  "proposed-decisions-Bad.md:9: decision 320: the title names no \`(files; cases)\`"
  "\`## For the integrator\` has no \`### Known issues\`"
  "\`## For the integrator\` has no \`### Rules that bit\`"
  "\`## For the integrator\` has no \`### Warts met\`"
  "proposed-decisions-Bad.md:16: a backlog item starts"
  "records check: "
)
for w in "${want[@]}"; do grep -qF -- "$w" <<<"$out" || fail "check Bad does not say: $w"$'\n'"$out"; done
grep -q 'decision 150' <<<"$out" && fail "Bad's 150 has no range to be outside of: $out"
out=$(rec check proposed-decisions-Good.md proposed-decisions-Bad.md docs/../proposed-decisions-Good.md) && fail "check passed a repeated number"
grep -qF "decision 310 is also proposed by proposed-decisions-Good.md" <<<"$out" || fail "a number two files propose: $out"

# fold --dry-run writes nothing; fold writes only the records and the inbox.
rm proposed-decisions-Bad.md && git -c user.name=t -c user.email=t commit -qam 'no Bad'
out=$(rec fold --round L2 --dry-run proposed-decisions-Good.md)
grep -qxF '+311. *A wrapped entry (d.rs; A-d).*' <<<"$out" || fail "dry run diff: $out"
[ -z "$(git status --porcelain)" ] || fail "the dry run wrote: $(git status --porcelain)"
out=$(rec fold --round L2 proposed-decisions-Good.md) || fail "fold: $out"
grep -qxF "records fold: 2 decision(s): 310, 311; 2 backlog item(s) in L2; 4 inbox line(s)" <<<"$out" || fail "fold summary: $out"
[ "$(git status --porcelain | sort | tr '\n' ' ')" = " M docs/backlog.md  M docs/decisions.md ?? records-inbox-L2.md " ] \
  || fail "fold touched: $(git status --porcelain)"
python3 - <<'EOF' || fail "the folded log"
import sys
sys.path.insert(0, "scripts")
import metrics, harness
text = open("docs/decisions.md").read()
want = """300. *Another (b.rs; R-y).* Body.

310. *R-A × R-C, a borrow kept past a write (hole, found by review) (src/c.rs; R-a-c).*
  **Closes:** 100.
  The root cause was a stale loan.
  It is gone.
  Checked: `x. Y` stays one sentence.

311. *A wrapped entry (d.rs; A-d).*
  Its first sentence.
  Its second sentence, on a continuation line.

**Known gaps.**"""
assert want in text, text
log = metrics.decisions_text()
# The wrapped entry is one entry: its `**Closes:**` list on a continuation line is read, its hole counted.
assert metrics.closures(log) == {310: ([100], 0)}, metrics.closures(log)
assert metrics.decisions(log) == (311, 2), metrics.decisions(log)
assert [n for n, _, _ in metrics.entries(log)] == [100, 120, 200, 300, 310, 311]
# A nested list three spaces in is no continuation: entry 200's line is as written.
assert "200. *An old entry (a.rs; A-x).* Its body." in metrics.logical_lines(log)
assert harness.decision_log() == [], harness.decision_log()
backlog = open("docs/backlog.md").read()
assert backlog.endswith("""## L2

- L2. *Round r9: the streams' leftovers, folded by `just records fold`.*
  1. *A drop row that follows the type argument* (stream Good, decision 310): "a row atom `drops(E)`."
  2. *Coherence that knows `Bytes`* (stream Good, decision 311): "unify no fresh variable with it."
"""), backlog
inbox = open("records-inbox-L2.md").read()
for line in ["## Known issues\n\n- (stream Good) `r.ok()` on a `Result` holding a `String` is refused.",
             "## Facts dug for\n\n- (stream Good) The std `.iface` files",
             "## Rules that bit\n\n- (stream Good) Rule 41: a brief's claim was not run first.",
             "## Warts met\n\n- (stream Good) *`Buf` has no plain way to push a linear value*",
             "## Other notes\n\n- (stream Good) The gate ran at abc1234."]:
    assert line in inbox, inbox
EOF
git add -A && git -c user.name=t -c user.email=t commit -qm fold

# A second fold changes nothing; an item added to the side file lands as the section's next item.
out=$(rec fold --round L2 proposed-decisions-Good.md)
grep -qxF "records fold: 0 decision(s); 0 backlog item(s) in L2; 0 inbox line(s)" <<<"$out" || fail "refold: $out"
[ -z "$(git status --porcelain)" ] || fail "a second fold wrote: $(git diff)"
sed -i 's/^- \*Coherence.*/&\n- *A third item* (311): its step./' proposed-decisions-Good.md
rec fold --round L2 proposed-decisions-Good.md >/dev/null
[ "$(tail -n1 docs/backlog.md)" = '  3. *A third item* (stream Good, decision 311): "its step."' ] || fail "item 3: $(tail -n2 docs/backlog.md)"
git checkout -q -- . && git clean -qfd

# Past the live file's budget, the oldest entries move verbatim to a part named for them.
python3 - <<'EOF' || fail "the part split"
import pathlib, sys
sys.path.insert(0, "scripts")
import records, harness
records.LIVE_BYTES, records.LIVE_AFTER_SPLIT = 700, 600
side = pathlib.Path("proposed-decisions-More.md")
side.write_text("# Proposed decisions: More (round r9)\n\nrange: 320-329\n\n## Decisions\n\n"
                "320. *A third (g.rs; A-g).* " + "Word. " * 40 + "\n")
assert records.main(["fold", "--round", "L2", str(side)]) == 0
part = pathlib.Path("docs/decisions/200-310.md").read_text()
assert part.startswith("# Decisions 200–310\n\n") and "\n200. *An old entry" in part and "\n  It is gone.\n" in part, part
live = pathlib.Path("docs/decisions.md").read_text()
assert "200. *" not in live and "311. *A wrapped entry" in live and "320. *A third" in live, live
assert harness.decision_log() == [], harness.decision_log()
EOF
git checkout -q -- . && git clean -qfd

# A side file whose subsections are a bold line or `Name:` alone still folds; what names no subsection
# goes to the inbox's other notes.
printf '# Proposed decisions: Loose (round r9)\n\nrange: 330-339\n\n## Decisions\n\n330. *Loose (l.rs; A-l).* Body.\n\n## For the integrator\n\nGate: green.\n\n**Backlog**\n\n- *A loose item* (330): a step.\n\nKnown issues:\n\n- a user meets this.\n' >proposed-decisions-Loose.md
out=$(rec fold --round L2 --dry-run proposed-decisions-Loose.md)
for w in '+  3. *A loose item* (stream Loose, decision 330): "a step."' '+- (stream Loose) a user meets this.' '+- (stream Loose) Gate: green.'; do
  grep -qxF -- "$w" <<<"$out" || fail "loose headings: no $w"$'\n'"$out"
done
rm proposed-decisions-Loose.md

# A fold refuses a number at or below the last part's largest, and writes nothing.
printf '# Proposed decisions: Low (round r9)\n\nrange: 110-119\n\n## Decisions\n\n110. *Low (h.rs; A-h).* Body.\n' >proposed-decisions-Low.md
out=$(rec fold --round L2 proposed-decisions-Low.md 2>&1) && fail "fold took 110"
grep -qF "decision 110 is not above 120, the last part's largest" <<<"$out" || fail "low number: $out"
[ "$(git status --porcelain)" = "?? proposed-decisions-Low.md" ] || fail "a refused fold wrote: $(git status --porcelain)"
rm proposed-decisions-Low.md

# placeholders: r8900's `PLACEHOLDER(…)` and r8600's `WORD PLACEHOLDER` fail; prose about them does not.
printf 'The landing PLACEHOLDER(landing commit).\nThe step re-run: RERUN PLACEHOLDER.\n' >docs/status.md
out=$(rec placeholders) && fail "placeholders passed: $out"
grep -qF "docs/status.md:1: a placeholder" <<<"$out" && grep -qF "docs/status.md:2: a placeholder" <<<"$out" || fail "placeholders: $out"
echo 'The closing documents carried PLACEHOLDER strings, marked PLACEHOLDER for the results.' >docs/status.md
[ "$(rec placeholders)" = "records placeholders: ok" ] || fail "prose about placeholders: $(rec placeholders)"
echo "records_test: ok"
