#!/usr/bin/env python3
"""The integrator's fold of a round's side files into the shared records (docs/agent/loop.md "Close",
docs/agent/rules.md 7 and 15, docs/process.md §7).

  records.py next [n] [--tree <path>…] [--branch <name>…]
      the next free decision number, or a free range of n, over the decision log and every
      proposed-decisions-*.md (its entries and its declared range) in this tree, the trees and the branches
  records.py check <side-file>…
      each side file's form (docs/commands.md "records"); exit 1 with one line per defect
  records.py fold --round L<N> [--dry-run] <side-file>…
      the entries into docs/decisions.md in number order (the oldest moved to a new part past its budget),
      the backlog items into docs/backlog.md `## L<N>`, the rest into records-inbox-L<N>.md; with
      --dry-run, the diff it would write
  records.py placeholders
      tracked documents holding a closing document's placeholder marker; exit 1 on one
"""
import difflib
import re
import subprocess
import sys
from pathlib import Path

from metrics import CLOSES, EXAMINED, LIST_HEAD, LogError, decision_files, entries, is_hole, logical_lines

ROOT = Path(__file__).resolve().parent.parent
LIVE = ROOT / "docs" / "decisions.md"
BACKLOG = ROOT / "docs" / "backlog.md"
# scripts/harness.py's budgets: past LIVE_BYTES the oldest entries move to a part, until the live file is at
# most LIVE_AFTER_SPLIT, so the next round's fold has room (the r8900 close left 368 KB of 400).
LIVE_BYTES = 400_000
LIVE_AFTER_SPLIT = 360_000
PART_INTRO = ('Numbered entries of [docs/decisions.md](../decisions.md) "Decisions and verdict changes forced by '
              'implementation", moved here verbatim and in order. Grep `docs/decisions.md docs/decisions/`.')
KNOWN_GAPS = "**Known gaps.**"

SIDE_NAME = re.compile(r"proposed-decisions-([^/]+)\.md")
SIDE_TITLE = re.compile(r"# Proposed decisions: (\S+) \(round (r\d+)\)")
RANGE = re.compile(r"range: (\d+)-(\d+)")
ENTRY = re.compile(r"(\d+)\. ")
LOG_ENTRY = re.compile(r"^(\d{3,})\. \*", re.M)
TITLE = re.compile(r"(\d+)\. \*(.+?)\.\*(?=\s|$)")
# process.md §1.1: a hole fix's title says who found it (the contract names generator, mutation, proof,
# review or spike; the log also has `found by the Rust oracle`, `found while …`, `reported hole`).
FOUND_BY = re.compile(r"\bfound (?:by|while|during|in)\b|\breported hole\b")
HOLE_MEANT = re.compile(r"\(hole\b|\bhole, found by\b")
# Rule 15: an entry is the decision; what the integrator should do goes under `## For the integrator`.
INSTRUCTION = re.compile(r"\b(?:please|for the integrator|integrator(?:'s)? (?:should|must|needs?|to)|note to"
                         r"|if you|you should|TODO)\b", re.I)
# A closing document's unfilled result: `PLACEHOLDER(what)` (r8900's close) or `WORD PLACEHOLDER` (r8600's).
PLACEHOLDER = re.compile(r"PLACEHOLDER\(|\b[A-Z][A-Z-]*[A-Z] PLACEHOLDER\b")
# The contract's subsections of `## For the integrator`, by the words their headings start with.
KINDS = [("backlog", "Backlog"), ("known", "Known issues"), ("fact", "Facts dug for"),
         ("rule", "Rules that bit"), ("wart", "Warts met"), ("retrospective", "Retrospective")]
REQUIRED = ["backlog", "known", "fact", "rule", "wart"]
# A subsection of `## For the integrator`: `### Name` (the contract's form), or a line alone that names one
# of KINDS, `**Backlog**`, `**Known issues.**` or `Facts dug for:` (read by fold, accepted by check).
SUBHEAD = re.compile(r"#{3,4} (.+?)|\*\*([^*]{3,40}?)[.:]?\*\*:?|([A-Z][\w ']{2,30}):")


class Defect(Exception):
    pass


def kind_of(heading):
    h = heading.strip().lower()
    for key, _ in KINDS:
        if h.startswith(key) or h.startswith("standing " + key):
            return key
    return None


def blocks(lines):
    """Paragraphs and list items: `(line number, text)`, each item's indented lines joined to it by a space."""
    out = []
    for n, line in lines:
        if not line.strip():
            out.append(None)
        elif out and out[-1] is not None and (line.startswith(" ") or not re.match(r"[-*] |\d+\. ", line)):
            out[-1] = (out[-1][0], out[-1][1] + " " + line.strip())
        else:
            out.append((n, line.strip()))
    return [b for b in out if b is not None]


class Side:
    """A stream's side file, parsed: its stream, round, range, entries and notes."""

    def __init__(self, path, text=None):
        self.path = str(path)
        self.text = Path(path).read_text() if text is None else text
        m = SIDE_NAME.fullmatch(Path(path).name)
        self.stream = m.group(1) if m else Path(path).stem
        lines = self.text.splitlines()
        self.title = SIDE_TITLE.fullmatch(lines[0]) if lines else None
        self.round = self.title.group(2) if self.title else None
        second = next((l for l in lines[1:] if l.strip()), "")
        r = RANGE.fullmatch(second.strip())
        self.range = (int(r.group(1)), int(r.group(2))) if r else None
        self.defects = []
        self.entries = []      # (line number, number, [physical lines])
        self.stray = []        # line numbers in `## Decisions` outside any entry
        self.notes = {}        # kind -> [(line number, text)]
        self.other = []        # free text under `## For the integrator`
        self.subsections = []  # kinds of the `###` headings under `## For the integrator`
        self.integrator = False
        section, sub, para, integrator = None, None, False, False
        body = {}
        for n, line in enumerate(lines, 1):
            if line.startswith("## "):
                section, sub = line[3:].strip(), None
                integrator = section.lower().startswith("for the integrator")
                self.integrator |= integrator
                continue
            if section and integrator and (h := SUBHEAD.fullmatch(line.strip())):
                name = next(g for g in h.groups() if g)
                if line.startswith("#") or kind_of(name):
                    sub = name
                    self.subsections.append(kind_of(sub))
                    continue
            if section is None or section.lower() == "decisions":
                if ENTRY.match(line) and (section or LOG_ENTRY.match(line)):
                    self.entries.append((n, int(ENTRY.match(line).group(1)), [line], []))
                    para = True
                elif self.entries and para and re.match(r"  \S", line):
                    self.entries[-1][2].append(line)
                elif self.entries and (line.strip() or self.entries[-1][3]):
                    # Rule 15 wants one paragraph; what follows it is carried verbatim, and `check` names it.
                    para = False
                    self.entries[-1][3].append(line)
                    if line.strip():
                        self.stray.append(n)
                elif self.entries:
                    para = False
                elif line.strip() and section:
                    self.stray.append(n)
                continue
            key = kind_of(sub) if sub else None if integrator else kind_of(section)
            where = key or ("other" if integrator else None)
            if where:
                body.setdefault(where, []).append((n, line))
        self.entries = [(n, num, para, "\n".join(extra).strip("\n")) for n, num, para, extra in self.entries]
        for where, ls in body.items():
            items = blocks(ls)
            if where == "other":
                self.other = items
            else:
                self.notes[where] = [(n, t) for n, t in items
                                     if not re.match(r"(?:[-*] )?none\b", t, re.I)]

    def joined(self, lines):
        return lines[0] + "".join(" " + l[2:] for l in lines[1:])


def log_numbers():
    numbers = {}
    for p in decision_files():
        for m in LOG_ENTRY.finditer(p.read_text()):
            numbers.setdefault(int(m.group(1)), p)
    return numbers


def log_entries():
    """{number: the entry's first paragraph, continuation lines joined} over the whole log."""
    out = {}
    for p in decision_files():
        for line in logical_lines(p.read_text()):
            m = LOG_ENTRY.match(line)
            if m:
                out.setdefault(int(m.group(1)), line)
    return out


# ---- check ----

def strip_quoted(text):
    return re.sub(r"`[^`]*`|\"[^\"]*\"|“[^”]*”", "", text)


def entry_defects(where, number, text):
    """The defects of one entry's text (its lines joined)."""
    out = []
    m = TITLE.match(text)
    if not m:
        return [f"{where}: decision {number}: no title: write `{number}. *Title (files; cases).* Body.`"]
    title = m.group(2)
    if not title.endswith(")"):
        out.append(f"{where}: decision {number}: the title names no `(files; cases)` before its closing `.*`")
    if is_hole(title) and not FOUND_BY.search(title):
        out.append(f"{where}: decision {number}: a hole title says who found it: "
                   "`(hole, found by <generator|mutation|proof|review|spike>)` (process.md §1.1)")
    if HOLE_MEANT.search(title) and not is_hole(title):
        out.append(f"{where}: decision {number}: the title reads as a hole fix but scripts/metrics.py's `is_hole` "
                   "does not count it: put `hole, found by …` first in the title's last parenthesis, at most 40 "
                   "characters in (process.md §1.1)")
    try:
        found = list(entries(text))[0][2]
    except LogError as e:
        out.append(f"{where}: {e}")
        found = {}
    for h in re.finditer(r"\*\*(Holes examined|Closes):\*\*", re.sub(r"`[^`]*`", lambda c: " " * len(c.group(0)), text)):
        if not any(e.start() <= h.start() < e.end() for e in found.values()):
            out.append(f"{where}: decision {number}: its `**{h.group(1)}:**` list is not right after the title"
                       " (or the other list), where scripts/metrics.py reads it (process.md §1.5, §2.7)")
    if INSTRUCTION.search(strip_quoted(text)):
        out.append(f"{where}: decision {number}: an instruction to the integrator inside an entry; move it under "
                   "`## For the integrator` (rule 15)")
    return out


def check_side(side, used, taken):
    """Defects of one side file. `used`: numbers in the log; `taken`: {number: side file} so far."""
    out = []
    p = side.path
    if not side.title:
        out.append(f"{p}:1: the first line is not `# Proposed decisions: <Name> (round r<N>)`")
    if not side.range:
        out.append(f"{p}: no `range: NNNN-NNNN` line after the title (the stream's numbers, from its brief)")
    if not re.search(r"^## Decisions$", side.text, re.M):
        out.append(f"{p}: no `## Decisions` section")
    for n in side.stray:
        out.append(f"{p}:{n}: a line in `## Decisions` that is no entry's paragraph: an entry is one paragraph, its"
                   " continuation lines indented by two spaces (rule 15)")
    prev = None
    for n, number, lines, _ in side.entries:
        where = f"{p}:{n}"
        if side.range and not side.range[0] <= number <= side.range[1]:
            out.append(f"{where}: decision {number} is outside the file's range {side.range[0]}-{side.range[1]}")
        if prev is not None and number <= prev:
            out.append(f"{where}: decision {number} is not above the entry before it, {prev}")
        if number in used:
            out.append(f"{where}: decision {number} is already in {used[number].relative_to(ROOT)}")
        if number in taken and taken[number] != p:
            out.append(f"{where}: decision {number} is also proposed by {taken[number]}")
        taken.setdefault(number, p)
        prev = number
        out += entry_defects(where, number, side.joined(lines))
    if side.integrator:
        for key in REQUIRED:
            if key not in side.subsections:
                name = dict(KINDS)[key]
                out.append(f"{p}: `## For the integrator` has no `### {name}` (write `none.` under it if empty)")
        for n, text in side.notes.get("backlog", []):
            if not re.match(r"[-*] \*[^*]+\*|\d+\. \*[^*]+\*", text):
                out.append(f"{p}:{n}: a backlog item starts `- *Title* (decision NNNN): `, then its smallest"
                           " next step")
    return out


def check(paths):
    used, taken, out = log_numbers(), {}, []
    for path in paths:
        out += check_side(Side(path), used, taken)
    for line in out:
        print(line)
    print(f"records check: {len(out)} defect(s)" if out else f"records check: ok ({len(paths)} file(s))")
    return 1 if out else 0


# ---- next ----

def git(*args, cwd=ROOT):
    return subprocess.run(["git", "-C", str(cwd), *args], capture_output=True, text=True, check=True).stdout


def side_files_in_tree(tree):
    out = git("ls-files", "--cached", "--others", "--exclude-standard", "proposed-decisions-*.md", cwd=tree)
    return [Side(Path(tree) / f) for f in sorted(set(out.split())) if (Path(tree) / f).exists()]


def side_files_on_branch(branch):
    names = git("ls-tree", "--name-only", branch).split()
    return [Side(n, git("show", f"{branch}:{n}")) for n in names if SIDE_NAME.fullmatch(n)]


def next_free(argv):
    count, trees, branches, mode = 1, [], [], None
    for a in argv:
        if a in ("--tree", "--branch"):
            mode = a
        elif mode == "--tree":
            trees.append(a)
        elif mode == "--branch":
            branches.append(a)
        elif a.isdigit() and int(a) > 0:
            count = int(a)
        else:
            raise Defect(f"records next: unexpected argument `{a}`")
    used = set(log_numbers())
    sides = side_files_in_tree(ROOT) + [s for t in trees for s in side_files_in_tree(t)] + [
        s for b in branches for s in side_files_on_branch(b)]
    for s in sides:
        used.update(num for _, num, _, _ in s.entries)
        if s.range:
            used.update(range(s.range[0], s.range[1] + 1))
    first = max(used, default=0) + 1
    print(first if count == 1 else f"{first}-{first + count - 1}")
    return 0


# ---- fold ----

def wrap(entry):
    """An entry one sentence per line, continuation lines indented by two spaces (process.md §7): split only
    at a single space after a sentence's period, outside code spans and parentheses, never in the title, so
    joining the lines by a space gives the entry back."""
    m = TITLE.match(entry)
    start = m.end() if m else len(entry)
    out, last, code, depth = [], 0, False, 0
    for i, c in enumerate(entry):
        if c == "`":
            code = not code
        elif code:
            continue
        elif c == "(":
            depth += 1
        elif c == ")":
            depth = max(depth - 1, 0)
        elif (c == " " and i >= start and depth == 0 and (i == start or entry[i - 1] == ".")
              and i + 1 < len(entry) and entry[i + 1] != " " and (entry[i + 1].isupper() or entry[i + 1] in "*`")
              and not re.search(r"\b(?:e\.g|i\.e|cf|vs|etc)\.$", entry[:i])):
            out.append(entry[last:i])
            last = i + 1
    out.append(entry[last:])
    return "\n".join([out[0]] + ["  " + s for s in out[1:]])


def entry_blocks(text):
    """The live file split: (head, [(number, block)], tail), a block an entry through the line before the
    next entry or `**Known gaps.**`, blank lines included."""
    lines = text.splitlines(keepends=True)
    starts = [i for i, l in enumerate(lines) if LOG_ENTRY.match(l)]
    gaps = next((i for i, l in enumerate(lines) if l.startswith(KNOWN_GAPS)), None)
    if gaps is None:
        raise Defect(f"{LIVE.relative_to(ROOT)}: no `{KNOWN_GAPS}` line, where the newest entries end")
    starts = [i for i in starts if i < gaps]
    head_end = starts[0] if starts else gaps
    out = []
    for k, i in enumerate(starts):
        j = starts[k + 1] if k + 1 < len(starts) else gaps
        out.append((int(LOG_ENTRY.match(lines[i]).group(1)), "".join(lines[i:j])))
    return "".join(lines[:head_end]), out, "".join(lines[gaps:])


def fold_decisions(sides, files, notes):
    text = LIVE.read_text()
    head, live, tail = entry_blocks(text)
    existing = log_entries()
    parts = decision_files()[:-1]
    floor = max((int(m.group(1)) for p in parts for m in LOG_ENTRY.finditer(p.read_text())), default=0)
    new = []
    for side in sides:
        for n, number, lines, extra in side.entries:
            entry = side.joined(lines)
            if number in existing:
                if existing[number] != entry:
                    notes.append(f"{side.path}:{n}: decision {number} is in the log with other text; left as it is")
                continue
            if number <= floor:
                raise Defect(f"{side.path}:{n}: decision {number} is not above {floor}, the last part's largest;"
                             " renumber it (rule 7)")
            if any(number == k for k, _ in new):
                raise Defect(f"{side.path}:{n}: decision {number} is proposed twice in this fold")
            new.append((number, wrap(entry) + "\n\n" + (extra + "\n\n" if extra else "")))
    if not new:
        return []
    live = sorted(live + new, key=lambda kv: kv[0])
    if len("".join([head, *[b for _, b in live], tail]).encode()) > LIVE_BYTES:
        moved = []
        while live and len("".join([head, *[b for _, b in live], tail]).encode()) > LIVE_AFTER_SPLIT:
            moved.append(live.pop(0))
        first, last = moved[0][0], max(k for k, _ in moved)
        body = "".join(b for _, b in moved).rstrip("\n") + "\n"
        part = ROOT / "docs" / "decisions" / f"{first}-{last}.md"
        files[part] = f"# Decisions {first}–{last}\n\n{PART_INTRO}\n\n{body}"
        notes.append(f"decisions {first}-{last}: moved verbatim to {part.relative_to(ROOT)}")
    files[LIVE] = "".join([head, *[b for _, b in live], tail])
    return [k for k, _ in new]


def backlog_item(side, text):
    """A side file's backlog item (`- *Title* (decision N): next step`, or r8900's `**Title.**` and untitled
    forms) as docs/backlog.md's item form, without its number."""
    text = re.sub(r"^(?:[-*]|\d+\.) ", "", text)
    m = re.match(r"(\*\*?)(.+?)\1(?!\*)\s*(?:\(([^()]*(?:\([^()]*\)[^()]*)*)\))?\s*[:.]?\s*(.*)$", text)
    if m:
        _, title, paren, rest = m.groups()
    else:
        # An untitled item: its title runs to the first `: ` or `. ` outside a code span, within 120
        # characters; past that, its first words, and the whole item is the quote.
        cut = next((c.start() for c in re.finditer(r"[:.] ", text)
                    if c.start() < 120 and text[:c.start()].count("`") % 2 == 0), None)
        if cut is not None:
            title, rest = text[:cut], text[cut + 2:]
        else:
            words = text.split(" ")
            title, rest = " ".join(words[:8]) + ("…" if len(words) > 8 else ""), text
            if title.count("`") % 2:
                title = title.rstrip("…") + "`…"
        paren = None
    title = title.strip().rstrip(".:")
    cite = f"stream {side.stream}"
    if paren:
        cite += ", " + (re.sub(r"^(?:decisions? )?(\d+(?:(?:, | and |[-–])\d+)*)$",
                               lambda d: ("decisions " if re.search(r"\D", d.group(1)) else "decision ") + d.group(1),
                               paren))
    return f"*{title.strip()}* ({cite})" + (f': "{rest.strip()}"' if rest.strip() else "")


def fold_backlog(sides, round_n, files):
    text = files.get(BACKLOG, BACKLOG.read_text())
    lines = text.splitlines(keepends=True)
    heads = [(i, int(m.group(1))) for i, l in enumerate(lines) if (m := re.match(r"## L(\d+)\b", l))]
    here = next((i for i, n in heads if n == round_n), None)
    if here is None:
        after = next((i for i, n in heads if n > round_n), len(lines))
        rounds = sorted({s.round for s in sides if s.round})
        what = f"Round {', '.join(rounds)}" if rounds else "The round"
        section = [f"## L{round_n}\n", "\n", f"- L{round_n}. *{what}: the streams' leftovers, folded by `just records fold`.*\n"]
        if after and lines[after - 1].strip():
            section.insert(0, "\n")
        if after < len(lines):
            section.append("\n")
        if after == len(lines) and lines and not lines[-1].endswith("\n"):
            lines[-1] += "\n"
        lines[after:after] = section
        here = after + (1 if section[0] == "\n" else 0)
    end = next((i for i in range(here + 1, len(lines)) if lines[i].startswith("## ")), len(lines))
    body = "".join(lines[here:end])
    numbers = [int(n) for n in re.findall(r"^  (\d+)\. ", body, re.M)]
    nxt = max(numbers, default=0) + 1
    insert = end
    while insert > here + 1 and not lines[insert - 1].strip():
        insert -= 1
    added = []
    for side in sides:
        for _, item in side.notes.get("backlog", []):
            form = backlog_item(side, item)
            key = form.split(f" (stream {side.stream}")[0] + f" (stream {side.stream}"
            if key in body or any(key in a for a in added):
                continue
            added.append(f"  {nxt}. {form}\n")
            nxt += 1
    if not added:
        return 0
    lines[insert:insert] = added
    files[BACKLOG] = "".join(lines)
    return len(added)


def fold_inbox(sides, round_n, files):
    path = ROOT / f"records-inbox-L{round_n}.md"
    old = path.read_text() if path.exists() else ""
    sections = {name: [] for _, name in KINDS[1:]} | {"Other notes": []}
    for side in sides:
        for key, name in KINDS[1:]:
            for _, t in side.notes.get(key, []):
                sections[name].append(f"- (stream {side.stream}) {re.sub(r'^[-*] ', '', t)}")
        for _, t in side.other:
            sections["Other notes"].append(f"- (stream {side.stream}) {re.sub(r'^[-*] ', '', t)}")
    have = set(old.splitlines())
    if not old:
        old = (f"# Records inbox L{round_n}\n\nWritten by `just records fold`: what the streams' side files say for "
               "the integrator to place by hand (roadmap.md \"Known issues\", the routed docs, the retrospective).\n")
    text, added = old, 0
    for name, items in sections.items():
        fresh = [i for i in items if i not in have]
        if not fresh:
            continue
        head = f"## {name}"
        if head not in have:
            text = text.rstrip("\n") + f"\n\n{head}\n\n" + "\n".join(fresh) + "\n"
        else:
            parts = text.split(f"{head}\n", 1)
            rest = parts[1]
            cut = re.search(r"^## ", rest, re.M)
            cut = cut.start() if cut else len(rest)
            block = rest[:cut].rstrip("\n") + "\n" + "\n".join(fresh) + "\n" + ("\n" if cut < len(rest) else "")
            text = parts[0] + f"{head}\n" + block + rest[cut:]
        have.update(fresh)
        added += len(fresh)
    if added:
        files[path] = text
    return added


def fold(argv):
    dry, round_n, paths = False, None, []
    it = iter(argv)
    for a in it:
        if a == "--dry-run":
            dry = True
        elif a == "--round":
            m = re.fullmatch(r"L(\d+)", next(it, ""))
            if not m:
                raise Defect("records fold: --round takes L<N>, the backlog section (docs/backlog.md `## L<N>`)")
            round_n = int(m.group(1))
        else:
            paths.append(a)
    if round_n is None or not paths:
        raise Defect("records fold: usage: fold --round L<N> [--dry-run] <side-file>…")
    sides = [Side(p) for p in paths]
    files, notes = {}, []
    numbers = fold_decisions(sides, files, notes)
    items = fold_backlog(sides, round_n, files)
    inbox = fold_inbox(sides, round_n, files)
    for n in notes:
        print(n)
    for path, text in files.items():
        old = path.read_text() if path.exists() else ""
        if dry:
            sys.stdout.writelines(difflib.unified_diff(
                old.splitlines(keepends=True), text.splitlines(keepends=True),
                f"a/{path.relative_to(ROOT)}", f"b/{path.relative_to(ROOT)}"))
        elif old != text:
            path.write_text(text)
    numbers.sort()
    shown = ", ".join(map(str, numbers)) if len(numbers) < 12 else f"{numbers[0]}…{numbers[-1]}"
    print(f"records fold{' (dry run)' if dry else ''}: {len(numbers)} decision(s){': ' + shown if numbers else ''};"
          f" {items} backlog item(s) in L{round_n}; {inbox} inbox line(s)")
    if dry or not files:
        return 0
    from harness import decision_log  # the lint's log checks over what the fold wrote
    from metrics import decisions, decisions_text
    problems = decision_log()
    for p in problems:
        print(p)
    total, holes = decisions(decisions_text())
    print(f"records fold: the log's largest decision {total}, {holes} hole decisions (scripts/metrics.py)")
    return 1 if problems else 0


# ---- placeholders ----

def tracked_documents(root=ROOT):
    out = git("ls-files", "--cached", "--others", "--exclude-standard", "*.md", cwd=root)
    return [f for f in out.splitlines() if (Path(root) / f).is_file()]


def placeholder_findings(root=ROOT, paths=None):
    out = []
    for f in tracked_documents(root) if paths is None else paths:
        for n, line in enumerate((Path(root) / f).read_text(errors="replace").splitlines(), 1):
            if m := PLACEHOLDER.search(line):
                out.append(f"{f}:{n}: a placeholder (`{line[max(m.start() - 20, 0):m.end() + 30]}`): put the result"
                           " it stands for, or the sentence goes")
    return out


def placeholders():
    found = placeholder_findings()
    for f in found:
        print(f)
    print(f"records placeholders: {len(found)} found" if found else "records placeholders: ok")
    return 1 if found else 0


def main(argv):
    try:
        if argv[:1] == ["next"]:
            return next_free(argv[1:])
        if argv[:1] == ["check"] and len(argv) > 1:
            return check(argv[1:])
        if argv[:1] == ["fold"]:
            return fold(argv[1:])
        if argv == ["placeholders"]:
            return placeholders()
    except Defect as e:
        print(e, file=sys.stderr)
        return 1
    print(__doc__.strip(), file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
