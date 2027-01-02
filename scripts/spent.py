"""What builds left on this host that none will read again; scripts/landed.py lists it and removes it.

Lean's cache (decision 16408) is one for every checkout and grows for ever: each module's proof at each text it
ever had. What stays is what some worktree's build is made of, by its `.trace` files, and what was made in the
last `days`; anything else a build would make again. Two months had left 194 GiB, 21 of them in use.

A mutation pass works on copies of the tree, in `$TMPDIR/weir-mutants-<pid>`, tens of GiB, and one that is
killed leaves them.
"""

import json
import os
import pathlib
import shutil
import time
from collections.abc import Iterator

# The model's package: another Lean project of the host keeps its own.
PACKAGE = "kw"
PASS = "weir-mutants-"


def files_named(answer: object) -> Iterator[str]:
    """Every string in an answer of Lean's cache: the names of its files are among them."""
    match answer:
        case str():
            yield answer
        case dict():
            for v in answer.values():
                yield from files_named(v)
        case list():
            for v in answer:
                yield from files_named(v)


def lean_cache(cache: pathlib.Path, trees: list[str], days: float) -> tuple[list[pathlib.Path], list[pathlib.Path]]:
    """The answers and the files of one Lean cache that go, in the order in which they must."""
    used = set()
    for tree in trees:
        for trace in pathlib.Path(tree, "model/.lake/build").rglob("*.trace"):
            try:
                used.add(json.loads(trace.read_text()).get("depHash"))
            except (ValueError, OSError):
                # One that a build is writing: it is of the last days.
                pass
    young = time.time() - days * 86400
    spent, kept = [], set()
    for answer in (cache / "outputs").rglob("*.json"):
        if answer.parent.name == PACKAGE and answer.stem not in used and answer.stat().st_mtime < young:
            spent.append(answer)
        else:
            kept.update(files_named(json.loads(answer.read_text())))
    files = [
        f for f in (cache / "artifacts").iterdir() if f.name not in kept and f.stat(follow_symlinks=False).st_mtime < young
    ]
    return spent, files


def dead_passes(under: pathlib.Path) -> list[pathlib.Path]:
    """The copies of mutation passes that no longer run, at most five directories below `under`."""
    found = []
    for at, dirs, _ in os.walk(under):
        for d in dirs:
            pid = d.removeprefix(PASS)
            if pid != d and pid.isdigit() and not os.path.exists(f"/proc/{pid}"):
                if os.stat(os.path.join(at, d)).st_uid == os.getuid():
                    found.append(pathlib.Path(at, d))
        deep = len(pathlib.Path(at).relative_to(under).parts) >= 4
        dirs[:] = [] if deep else [d for d in dirs if not d.startswith(PASS)]
    return found


def spent(trees: list[str], scratch: pathlib.Path, days: float) -> dict[str, list[pathlib.Path]]:
    """What goes, by what it is. `trees` are the worktrees that stay."""
    found = {"of stopped mutation passes": dead_passes(scratch)}
    answers, files = [], []
    for cache in pathlib.Path.home().glob(".elan/toolchains/*/lake/cache"):
        a, f = lean_cache(cache, trees, days)
        answers += a
        files += f
    # An answer first: a build that reads one wants its files.
    found["of Lean's cache"] = answers + files
    return found


def remove(paths: list[pathlib.Path]) -> None:
    for p in paths:
        if p.is_dir() and not p.is_symlink():
            shutil.rmtree(p, ignore_errors=True)
        else:
            p.unlink(missing_ok=True)
