#!/usr/bin/env python3
"""What has landed and still lies about: branches, the worktrees they are checked out in, and the
branches of their runs on GitHub (`gate/*`, `bless/*`).

  landed.py                   says what would go, and what has landed and stays, with the reason
  landed.py --clean           removes it; `just land` ends with this
  landed.py --idle <hours>    what was touched later than this many hours ago stays (24)
  landed.py --into <branch>   what has landed there (master)

A branch has landed when master reaches its tip, when a commit of master has its very tree (a landing may be
one commit of what a branch has in many), or when such a branch reaches it: a stream's, merged into that one.

A worktree goes only when its commit has landed, no file of it is changed, no process stands or runs in it, it
is not locked (`git worktree lock` keeps one) and it was left alone for `--idle`; the trees that the recipes
keep, `<checkout>-landing` and `<checkout>-background`, never do. What its `.gitignore` names goes with it:
`target/` is what fills the disk. What is neither committed nor ignored, a stream's side files, is moved to
`.git/weir-landed/<worktree>/` first. A branch goes when no worktree holds it, and its tip stays as
`refs/weir/landed/<branch>/<commit>`: `git branch <name> <that ref>` has it back. Nothing is forced.

On GitHub a run's branch goes once its commit has landed, or after a week, when what the run kept is gone.

With them goes what builds left on this host that none will read again (scripts/spent.py): what no worktree
uses of Lean's cache, a week old, and the copies of a mutation pass that was killed.
"""

import argparse
import dataclasses
import os
import pathlib
import shutil
import subprocess
import sys
import time

import spent

# As long as gate.yml keeps what a run leaves.
RUN_DAYS = 7
RUNS = ("gate/", "bless/")
SPENT_DAYS = 7
# The trees that `just land` and `just background` make beside the checkout and build in again each time.
RECIPES = ("-landing", "-background")


def git(*args: str, cwd: str | None = None, check: bool = True) -> str:
    # No optional lock: to look at a worktree is not to touch it.
    env = os.environ | {"GIT_OPTIONAL_LOCKS": "0"}
    r = subprocess.run(["git", *args], cwd=cwd, env=env, check=check, capture_output=True, text=True)
    return r.stdout


@dataclasses.dataclass(frozen=True)
class Branch:
    name: str
    tip: str
    touched: float


@dataclasses.dataclass(frozen=True)
class Worktree:
    path: str
    head: str
    branch: str | None
    locked: bool
    touched: float


class Landed:
    """The commits that have landed in `into`: those it reaches, and all that a tip with a tree of its reaches."""

    def __init__(self, into: str, tips: dict[str, str]):
        trees = set(git("log", "--format=%T", into).split())
        seeds = [tip for tip, tree in tips.items() if tree in trees]
        reached = subprocess.run(
            ["git", "rev-list", "--stdin"], input="\n".join([into, *seeds]), check=True, capture_output=True, text=True
        )
        self.commits = set(reached.stdout.split())

    def __contains__(self, commit: str) -> bool:
        return commit in self.commits


def newest(*paths: pathlib.Path) -> float:
    return max((p.stat().st_mtime for p in paths if p.exists()), default=0.0)


def branches(common: pathlib.Path) -> tuple[list[Branch], dict[str, str]]:
    """Each local branch, and the tree of each tip."""
    found, tips = [], {}
    for line in git("for-each-ref", "--format=%(refname:short) %(objectname) %(tree)", "refs/heads").splitlines():
        name, tip, tree = line.split()
        found.append(Branch(name, tip, newest(common / "logs/refs/heads" / name)))
        tips[tip] = tree
    return found, tips


def worktrees() -> list[Worktree]:
    """Each but the first, the checkout that all are of."""
    found = []
    for block in git("worktree", "list", "--porcelain").strip().split("\n\n")[1:]:
        at = dict((l.split(" ", 1) + [""])[:2] for l in block.splitlines())
        # One whose directory is gone is `git worktree prune`'s.
        if "prunable" in at or not os.path.isdir(at["worktree"]):
            continue
        kept = pathlib.Path(git("rev-parse", "--absolute-git-dir", cwd=at["worktree"]).strip())
        found.append(
            Worktree(
                path=at["worktree"],
                head=at["HEAD"],
                branch=at["branch"].removeprefix("refs/heads/") if "branch" in at else None,
                locked="locked" in at,
                touched=newest(kept / "index", kept / "HEAD", kept / "logs/HEAD"),
            )
        )
    return found


def tree_paths() -> list[str]:
    """Every worktree, the checkout too."""
    found = git("worktree", "list", "--porcelain").splitlines()
    return [l.removeprefix("worktree ") for l in found if l.startswith("worktree ")]


def stands() -> list[tuple[str, str]]:
    """Where each process stands, and what it runs: (path, `<name> <pid>`)."""
    found = []
    for p in pathlib.Path("/proc").glob("[0-9]*"):
        for link in ("cwd", "exe"):
            try:
                found.append((os.readlink(p / link), f"{(p / 'comm').read_text().strip()} {p.name}"))
            except OSError:
                pass
    if not found:
        raise SystemExit("landed: no /proc to say which worktrees are in use")
    return found


def why_kept(w: Worktree, idle: float, in_use: list[tuple[str, str]]) -> str | None:
    """Why a worktree whose commit has landed stays, or None."""
    if w.locked:
        return "locked"
    if who := next((who for at, who in in_use if at == w.path or at.startswith(w.path + "/")), None):
        return f"in use: {who}"
    if (hours := (time.time() - w.touched) / 3600) < idle:
        return f"touched {hours:.0f} h ago"
    if changed := git("diff", "--name-only", "HEAD", cwd=w.path).splitlines():
        return f"{len(changed)} files changed: {changed[0]}"
    return None


def remove(w: Worktree, kept: pathlib.Path) -> bool:
    for side in git("ls-files", "-z", "--others", "--exclude-standard", cwd=w.path).split("\0")[:-1]:
        to = kept / pathlib.Path(w.path).name / side
        to.parent.mkdir(parents=True, exist_ok=True)
        shutil.move(pathlib.Path(w.path) / side, to)
    # It looks itself once more, and refuses one with a change.
    r = subprocess.run(["git", "worktree", "remove", w.path], capture_output=True, text=True)
    if r.returncode != 0:
        print(f"landed: {w.path} stays: {r.stderr.strip()}", file=sys.stderr)
    return r.returncode == 0


def retire(b: Branch) -> bool:
    git("update-ref", f"refs/weir/landed/{b.name}/{b.tip[:10]}", b.tip)
    # Only while it is where it was judged to be.
    return subprocess.run(["git", "update-ref", "-d", f"refs/heads/{b.name}", b.tip]).returncode == 0


def size(paths: list[pathlib.Path]) -> float:
    """In GiB, by the blocks of each file: clones share some, and less comes free."""
    total = 0
    for p in paths:
        each = p.rglob("*") if p.is_dir() else [p]
        total += sum(f.stat(follow_symlinks=False).st_blocks * 512 for f in each)
    return total / 2**30


def runs(landed: Landed, into: str) -> list[str]:
    """The branches of runs on GitHub that are of no more use."""
    done = []
    trees = set(git("log", "--format=%T", into).split())
    form = "--format=%(refname:lstrip=3) %(objectname) %(tree) %(committerdate:unix)"
    for line in git("for-each-ref", form, "refs/remotes/origin").splitlines():
        name, tip, tree, at = (line.split() + [""] * 4)[:4]
        if name.startswith(RUNS) and (
            tip in landed or tree in trees or time.time() - float(at) > RUN_DAYS * 86400
        ):
            done.append(name)
    return done


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--clean", action="store_true")
    ap.add_argument("--idle", type=float, default=24)
    ap.add_argument("--into", default="master")
    ap.add_argument("--scratch", type=pathlib.Path, default="/var/tmp", help="where mutation passes work")
    o = ap.parse_args()
    common = pathlib.Path(git("rev-parse", "--path-format=absolute", "--git-common-dir").strip())
    remote = "origin" in git("remote").split()
    if remote and subprocess.run(["git", "fetch", "-q", "--prune", "origin"]).returncode != 0:
        remote = False
        print("landed: no answer from origin: its branches are left", file=sys.stderr)

    all_branches, tips = branches(common)
    landed = Landed(o.into, tips)
    here = git("worktree", "list", "--porcelain").split("\n\n")[0].splitlines()
    held = {l.removeprefix("branch refs/heads/") for l in here if l.startswith("branch ")} | {o.into}
    of_recipes = {here[0].removeprefix("worktree ") + r for r in RECIPES}
    in_use = stands()
    going, staying = [], []
    for w in worktrees():
        if w.path in of_recipes:
            continue
        why = why_kept(w, o.idle, in_use) if w.head in landed else "not landed"
        if why is None:
            going.append(w)
            continue
        if w.branch:
            held.add(w.branch)
        if why != "not landed":
            staying.append((w.path, why))
    old = time.time() - o.idle * 3600
    done = [b for b in all_branches if b.tip in landed and b.name not in held and b.touched < old]
    on_github = runs(landed, o.into) if remote else []
    leaving = {w.path for w in going}
    left = spent.spent([t for t in tree_paths() if t not in leaving], o.scratch, SPENT_DAYS)

    if not o.clean:
        for what, names in (
            ("worktree", [w.path for w in going]),
            ("branch", [b.name for b in done]),
            ("on GitHub", on_github),
            ("stays", [f"{path}: {why}" for path, why in staying]),
        ):
            for n in names:
                print(f"{what}: {n}")
        print(
            f"landed: {len(going)} worktrees, {len(done)} branches and {len(on_github)} on GitHub would go"
            f" (--clean); {len(staying)} worktrees of landed commits stay"
        )
        for what, paths in left.items():
            if paths:
                print(f"spent: {len(paths)} files and directories {what}, {size(paths):.0f} GiB, would go")
        return 0

    free = shutil.disk_usage(common).free
    gone = [w for w in going if remove(w, common / "weir-landed")]
    stuck = {w.branch for w in going if w not in gone}
    retired = [b for b in done if b.name not in stuck and retire(b)]
    if on_github and subprocess.run(["git", "push", "-q", "origin", "--delete", *on_github]).returncode != 0:
        on_github = []
    for paths in left.values():
        spent.remove(paths)
    freed = (shutil.disk_usage(common).free - free) / 2**30
    lately = sum(why.startswith("touched") for _, why in staying)
    print(
        f"landed: {len(gone)} worktrees, {len(retired)} branches and {len(on_github)} on GitHub removed,"
        f" {freed:.0f} GiB freed; {len(staying)} worktrees of landed commits stay, {lately} touched lately"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
