#!/usr/bin/env python3
"""What else runs in this repository's worktrees gives way to `just land` while it runs.

  land_aside.py hold <pid>     until process <pid> has ended: puts it and what it started in one
                               control group and what else works in a worktree or its scratch in
                               another, every few seconds, since each command starts new processes;
                               the first group has a hundred times the weight of the second, which
                               has the cpus as the first leaves them
  land_aside.py others <pid>   the processes `hold` would move, a line each

A landing beside ten streams' gates took twice its time and failed suites by their deadlines. The
groups are delegated scopes of the user's own systemd: they hold processes that were started
without knowing of it, need no root and end nothing. Weights and not cpus of their own: `taskset`
to cpus a group may not use fails, and with it the command of a stream that pins its work. Without
systemd nothing is held, and the landing says so.
"""

import os
import pathlib
import signal
import subprocess
import sys
import time

LANDING, ASIDE = "weir-land.scope", "weir-aside.scope"
SCRATCH = "/var/tmp/"
# Seconds between two looks: a suite started by a stream runs unheld that long.
EVERY = 3.0


def worktrees(repo="."):
    """The repository's checkout, then its other worktrees but the landing's own."""
    out = subprocess.run(["git", "-C", repo, "worktree", "list", "--porcelain"], capture_output=True, text=True)
    first, *more = [l.split(" ", 1)[1] for l in out.stdout.splitlines() if l.startswith("worktree ")]
    return [first, *(t for t in more if t != f"{first}-landing")]


def under(path, dirs):
    return any(path == d or path.startswith(d.rstrip("/") + "/") for d in dirs)


def moves(proc, landing, trees, uid):
    """Whether `proc` (`pid`, `parents`, `uid`, `cwd`, `exe`, `group`) is another's work: it runs in
    a worktree or in scratch, or a program built there. The checkout itself is where a person
    works: a shell, an editor and its `weir lsp` are left alone."""
    if proc["uid"] != uid or landing in proc["parents"] or proc["group"].endswith(ASIDE):
        return False
    others = [*trees[1:], SCRATCH]
    return under(proc["cwd"], others) or under(proc["exe"], others)


def processes():
    """Every process, with its chain of parents (itself among them)."""
    parent, found = {}, {}
    for d in pathlib.Path("/proc").iterdir():
        if not d.name.isdigit():
            continue
        try:
            parent[int(d.name)] = int((d / "stat").read_text().rsplit(")", 1)[1].split()[1])
            found[int(d.name)] = {
                "uid": d.stat().st_uid,
                "cwd": os.readlink(d / "cwd").removesuffix(" (deleted)"),
                "exe": os.readlink(d / "exe").removesuffix(" (deleted)"),
                "group": (d / "cgroup").read_text().strip(),
            }
        except OSError:  # it ended, or is another user's
            continue
    for pid, p in found.items():
        chain, at = [], pid
        while at in parent and at not in chain:
            chain.append(at)
            at = parent[at]
        yield {"pid": pid, "parents": chain, **p}


def alive(pid):
    try:
        os.kill(pid, 0)
        return pathlib.Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()[0] != "Z"
    except OSError:
        return False


def others(landing, trees):
    return [p["pid"] for p in processes() if moves(p, landing, trees, os.getuid())]


def systemctl(*args):
    return subprocess.run(["systemctl", "--user", *args], capture_output=True, text=True).returncode == 0


def scope(unit):
    """Starts the group `unit` unless it runs; the process that keeps an empty one there."""
    if systemctl("is-active", "--quiet", unit):
        return None
    systemctl("reset-failed", unit)
    keeper = subprocess.Popen(
        ["systemd-run", "--user", "--scope", "--quiet", "--collect", "-u", unit.removesuffix(".scope"),
         "-p", "Delegate=yes", "sleep", "infinity"],
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    for _ in range(50):
        if systemctl("is-active", "--quiet", unit):
            break
        time.sleep(0.1)
    return keeper


def attach(unit, pids):
    """Moves `pids`; one that ended meanwhile fails the call for all, so then each by itself."""
    def call(ps):
        cmd = ["busctl", "--user", "call", "org.freedesktop.systemd1", "/org/freedesktop/systemd1",
               "org.freedesktop.systemd1.Manager", "AttachProcessesToUnit", "ssau", unit, "", str(len(ps))]
        return subprocess.run([*cmd, *map(str, ps)], capture_output=True).returncode == 0
    return not pids or call(pids) or all([call([p]) for p in pids])


def hold(landing):
    trees = worktrees()
    try:
        keepers = [scope(LANDING), scope(ASIDE)]
    except OSError:
        keepers = []
    mine = [p["pid"] for p in processes() if landing in p["parents"] and os.getpid() not in p["parents"]]
    # Past the first: what another landing left there keeps running at the weight it has.
    if not keepers or not systemctl("set-property", "--runtime", LANDING, "CPUWeight=10000") \
            or not systemctl("set-property", "--runtime", ASIDE, "CPUWeight=100") or not attach(LANDING, [landing]):
        print("land: nothing holds the other work of these worktrees back (no systemd of the user's)", file=sys.stderr)
        return 1
    attach(LANDING, mine)
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(0))
    try:
        while alive(landing):
            attach(ASIDE, others(landing, trees))
            time.sleep(EVERY)
    finally:
        for k in keepers:
            if k:
                k.terminate()
    return 0


def main():
    match sys.argv[1:]:
        case ["hold", pid]:
            sys.exit(hold(int(pid)))
        case ["others", pid]:
            trees = worktrees()
            for p in others(int(pid), trees):
                try:
                    line = pathlib.Path(f"/proc/{p}/cmdline").read_bytes().replace(b"\0", b" ").decode(errors="replace")
                except OSError:
                    continue
                print(p, line[:120])
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
