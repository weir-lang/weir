#!/usr/bin/env python3
"""The files a landing writes itself: their text is computed from the rest of the tree, so any two
branches that move one conflict in it, or leave it stale once merged, though each is right alone.

  land_generated.py resolve <repo>   in a merge that stopped on conflicts, settle those in these
                                     files (the blessing then computes the text) and stage them;
                                     exit 1, naming the others, when a conflict is anywhere else or
                                     in a part written by hand
  land_generated.py settle <repo>    stage what the blessing moved of them, printing each path;
                                     whatever else moved is left unstaged, for a person to judge

They are the marked counts of the public pages and the block of docs/guarantees.md
(scripts/guarantees.py --write), the case lines of docs/corpus.md, src/stdlib/checked.txt, the
numbers of closures (`Clo__<n>`, which count std's items) in tests/cli/inline-hints.elab, and an
interface file, if each item in it reads as in one of the two merged commits: a `pub` item with
a third text is a change neither branch's review saw. Every other golden and pin is judged by hand.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

COUNTED = {"docs/guarantees.md", "README.md", "CHANGELOG.md", "docs/design.md", "docs/roadmap.md",
           "playground/landing/index.html"}
CORPUS = "docs/corpus.md"
CLOSURES = "tests/cli/inline-hints.elab"
FACTS = "src/stdlib/checked.txt"
# As scripts/pages.py and scripts/guarantees.py write them.
MARKER = re.compile(r"(<!-- n:[a-z-]+ -->).*?(<!-- /n -->)")
BLOCK = re.compile(r"(<!-- guarantees\.py: begin generated block[^\n]*\n).*?(<!-- guarantees\.py: end generated block)", re.S)
# As tests/spec.rs's `is_case_line`.
CASE = re.compile(r"^\*\*.+?\*\*\s*[✅❌].*\n\n?", re.M)


def git(repo, *args, ok=(0,)):
    r = subprocess.run(["git", "-C", repo, *args], capture_output=True, text=True)
    if r.returncode not in ok:
        sys.exit(f"land_generated: git {' '.join(args)}: {r.stderr.strip()}")
    return r.stdout if r.returncode == 0 else None


def interface(path):
    return path.endswith(".iface") and not path.startswith("tests/")


def generated(path):
    """Whether something in `path` is generated, or all of it."""
    return path in COUNTED | {CORPUS, CLOSURES, FACTS} or interface(path)


def by_hand(path, text):
    """`text` without what is generated in it, None for a file generated whole."""
    if path == CORPUS:
        return CASE.sub("", text)
    if path in COUNTED:
        return BLOCK.sub(r"\1\2", MARKER.sub(r"\1\2", text))
    if path == CLOSURES:
        return re.sub(r"Clo__\d+", "Clo__0", text)
    return None


def merged(path, base, ours, theirs):
    """The three texts merged outside the generated parts; None on a conflict there."""
    texts = [by_hand(path, t) for t in (ours, base, theirs)]
    if texts[0] is None:
        return ours
    with tempfile.TemporaryDirectory() as d:
        files = [Path(d) / n for n in ("ours", "base", "theirs")]
        for f, t in zip(files, texts):
            f.write_text(t)
        r = subprocess.run(["git", "merge-file", "-p", *map(str, files)], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None


def resolve(repo):
    left, done = [], []
    for path in git(repo, "diff", "--name-only", "--diff-filter=U", "-z").split("\0")[:-1]:
        text = None
        if generated(path):
            sides = [git(repo, "show", f":{n}:{path}", ok=(0, 128)) for n in (1, 2, 3)]
            # An interface both sides added has no base, and needs none.
            if None not in sides[1:] and (sides[0] is not None or by_hand(path, "") is None):
                text = merged(path, *sides)
        if text is None:
            left.append(path)
        else:
            done.append((path, text))
    if left:
        print("conflicts to resolve by hand: " + " ".join(left))
        return 1
    # rerere may have settled every one, by a resolution recorded in this repository.
    if not done:
        return 0 if git(repo, "rev-parse", "-q", "--verify", "MERGE_HEAD", ok=(0, 1)) else 1
    for path, text in done:
        (Path(repo) / path).write_text(text)
        git(repo, "add", "--", path)
    print("conflicts only in generated files: " + " ".join(p for p, _ in done))
    return 0


def items(text):
    """{item: its text} of an interface file; an item is known by its kind and name, its first
    line up to a bracket, `:` or `=`."""
    out = {}
    for block in re.split(r"\n(?=pub )", "\n" + (text or ""))[1:]:
        block = "\n".join(l for l in block.splitlines() if l.strip() and not l.startswith("#"))
        out[re.split(r"[(\[<{:=]", block, maxsplit=1)[0].strip()] = block
    return out


def reviewed(repo, path):
    """Whether each item of interface `path`, one that is gone included, is as a merged commit has it."""
    new = items((Path(repo) / path).read_text())
    sides = [items(git(repo, "show", f"{rev}:{path}", ok=(0, 128))) for rev in ("HEAD^1", "HEAD^2")]
    return all(new.get(k) in [s.get(k) for s in sides] for k in new.keys() | sides[0].keys() | sides[1].keys())


def settle(repo):
    for path in git(repo, "diff", "--name-only", "-z").split("\0")[:-1]:
        if not (Path(repo) / path).exists():
            continue
        if not generated(path):
            continue
        if interface(path):
            joins = reviewed(repo, path)
        else:
            joins = by_hand(path, (Path(repo) / path).read_text()) == by_hand(path, git(repo, "show", f"HEAD:{path}"))
        if joins:
            git(repo, "add", "--", path)
            print(path)
    return 0


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("resolve", "settle"):
        sys.exit(__doc__)
    sys.exit({"resolve": resolve, "settle": settle}[sys.argv[1]](sys.argv[2]))
