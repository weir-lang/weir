#!/usr/bin/env python3
"""The self-hosted `weir` (selfhost/weir.weir) against the Rust one, invocation by invocation.

    python3 scripts/selfhost_tool.py --ours <weir> --weir <weir> [--jobs n] [--show n] [--step n]
                                     [--files | --but-files] [--again <file>]
                                     [--known <file> [--bless]] [name…]

Each line of tests/selfhost_tool.d/*.list is a shell command, run once with each binary as `weir` in a
fresh copy of tests/selfhost_tool/ (`$T` is the repository). Two runs agree when their stdout, their
stderr and their exit status do. The count is printed per command, the word after `weir`; `name`
keeps the lines of those commands, and `--step n` every nth of them, with those of
tests/selfhost_tool.d/always, which every sample judges. `@each <glob> <command>` stands
for one line a file, `{}` its path.

Nearly all lines are such a command of `READERS`, which reads the file and writes nothing: `--files`
judges those alone, without a shell, a copy or a kept check, a thirtieth of a second each, so that all
20,000 are judged wherever a case or a checker moved (tests/selfhost_lines.rs); `--but-files` the
others (tests/selfhost_tool.rs). The lines that differ are written to `$TMPDIR/tool-missed`, which
`--again` reads. With `--known`, the lines whose answers may differ are the file's: one that differs
and is not there, or is there and agrees, is printed after `DRIFT ` and fails the run; `--bless`
rewrites the file by the lines judged.

Where the two print another interface of a program, a hole of one of the checkers may be behind it: one
believes less of a function than it does, and lets a caller through. So such a line there ends with
who wrote the caller that this would let through and found it refused, after what the self-hosted one
says: `less` where it leaves out anything that the Rust one says, else `more`.

    weir interface $T/examples/wc.weir # less: Name

`--bless` keeps that and adds a new line without it, which fails the run until it is said.

What the Rust binary answers a line is kept in `$TMPDIR/tool-kept`, by the binary, the line and the
files it reads: std and the documents are in the binary.
"""

import argparse
import collections
import concurrent.futures
import functools
import glob
import hashlib
import os
import pickle
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


# What only reads the file it is given.
READERS = ("check", "elaborate", "interface", "kernel", "query")


def reads(line):
    """Whether `line` is a command of `READERS` over one file of the repository, and no more."""
    return re.fullmatch(r"weir (?:%s)(?: [^ ;|&<>$'\"\\\\]+)* \$T/[^ ;|&<>$'\"\\\\]+" % "|".join(READERS), line) is not None


def lines(names):
    out = []
    lists = sorted(glob.glob(os.path.join(ROOT, "tests/selfhost_tool.d/*.list")))
    for l in (l for path in lists for l in open(path)):
        l = l.rstrip("\n")
        if not l.strip() or l.startswith("#"):
            continue
        if l.startswith("@each "):
            _, pattern, cmd = l.split(" ", 2)
            files = sorted(glob.glob(pattern, root_dir=ROOT, recursive=True))
            out += [cmd.replace("{}", "$T/" + f) for f in files]
        else:
            out.append(l)
    return [l for l in out if not names or command(l) in names]


def command(line):
    m = re.search(r"\bweir (\S+)", line)
    word = m.group(1) if m else "-"
    return word if re.fullmatch(r"[a-z]+", word) else "(none)"


def run(line, binary, dir, timeout):
    work = os.path.join(dir, "w")
    shutil.rmtree(dir, ignore_errors=True)
    shutil.copytree(os.path.join(ROOT, "tests/selfhost_tool"), work, symlinks=True)
    bin_ = os.path.join(dir, "bin")
    os.makedirs(bin_)
    os.symlink(os.path.abspath(binary), os.path.join(bin_, "weir"))
    env = {
        "PATH": bin_ + ":" + os.environ["PATH"],
        "HOME": os.path.join(dir, "home"),
        "XDG_CACHE_HOME": os.path.join(dir, "cache"),
        "WEIR_ROOT": ROOT,
        "TMPDIR": dir,
        "T": ROOT,
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_AUTHOR_NAME": "A", "GIT_AUTHOR_EMAIL": "a@a", "GIT_AUTHOR_DATE": "2026-01-01T00:00:00Z",
        "GIT_COMMITTER_NAME": "A", "GIT_COMMITTER_EMAIL": "a@a",
        "GIT_COMMITTER_DATE": "2026-01-01T00:00:00Z",
    }
    os.makedirs(env["HOME"])
    try:
        r = subprocess.run(["bash", "-c", line], cwd=work, env=env, stdin=subprocess.DEVNULL,
                           capture_output=True, timeout=timeout)
        # Each run has a directory of its own and each tree its own, whose names an answer may hold.
        def shown(b):
            return b.replace(dir.encode(), b"<dir>").replace(ROOT.encode(), b"<tree>")
        return r.returncode, shown(r.stdout), shown(r.stderr)
    except subprocess.TimeoutExpired:
        return "timeout", b"", b""


def scratch():
    """A directory for the runs: each starts from a copy of a hundred files and removes it, which on a
    busy disk takes twice as long as the runs themselves, so in memory where there is room."""
    base = "/dev/shm"
    try:
        room = os.statvfs(base)
        base = base if os.access(base, os.W_OK) and room.f_bavail * room.f_frsize > 4 << 30 else None
    except OSError:
        base = None
    # What one that was killed left there.
    for old in glob.glob(os.path.join(base, "weir-tool-*")) if base else []:
        pid = os.path.basename(old).split("-")[2]
        if not os.path.exists(f"/proc/{pid}"):
            subprocess.run(["chmod", "-R", "u+w", old], stderr=subprocess.DEVNULL)
            shutil.rmtree(old, ignore_errors=True)
    return tempfile.mkdtemp(prefix=f"weir-tool-{os.getpid()}-", dir=base)


def read(line, binary, dir, timeout):
    """`run` of a line that `reads`, in `dir`, which it leaves as it is."""
    argv = [os.path.abspath(binary), *line.replace("$T/", ROOT + "/").split()[1:]]
    env = {"PATH": os.environ["PATH"], "HOME": dir, "XDG_CACHE_HOME": dir, "TMPDIR": dir, "WEIR_ROOT": ROOT,
           "WEIR_CHECK_CACHE": "0", "WEIR_CHECK_THREADS": "1"}
    try:
        r = subprocess.run(argv, cwd=dir, env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "timeout", b"", b""
    return r.returncode, r.stdout.replace(ROOT.encode(), b"<tree>"), r.stderr.replace(ROOT.encode(), b"<tree>")


@functools.lru_cache(maxsize=None)
def digest(path):
    h = hashlib.sha256()
    for p in sorted(glob.glob(path + "/**", recursive=True)) if os.path.isdir(path) else [path]:
        if os.path.isfile(p):
            h.update(os.path.relpath(p, ROOT).encode() + b"\0" + open(p, "rb").read() + b"\0")
    return h.hexdigest()


class Kept:
    """The answers of one binary, on disk."""

    def __init__(self, binary):
        s = os.stat(binary)
        self.key = f"{s.st_mtime_ns} {s.st_size} {digest(os.path.join(ROOT, 'tests/selfhost_tool'))}"
        self.binary = binary
        self.dir = os.path.join(tempfile.gettempdir(), "tool-kept")
        os.makedirs(self.dir, exist_ok=True)

    def run(self, line, dir, timeout):
        named = [os.path.join(ROOT, p) for p in re.findall(r"\$T/([^\s;|&<>'\"]+)", line)]
        # A program's modules are beside it, or below.
        beside = [os.path.dirname(p) for p in named if p.count("/") > ROOT.count("/") + 2]
        read = " ".join(digest(p) for p in sorted(named + beside))
        key = hashlib.sha256(f"{self.key} {line} {read}".encode()).hexdigest()
        at = os.path.join(self.dir, key)
        if os.path.exists(at):
            return pickle.load(open(at, "rb"))
        r = run(line, self.binary, dir, timeout)
        if r[0] != "timeout":
            with open(at + dir.replace("/", "_"), "wb") as f:
                pickle.dump(r, f)
            os.replace(f.name, at)
        return r


def miss(line, theirs, ours):
    """Prints how the two answers to `line` differ."""
    print(f"--- {line}")
    if theirs[0] != ours[0]:
        print(f"  exit {theirs[0]}, ours {ours[0]}")
    with tempfile.TemporaryDirectory() as at:
        for what, x, y in (("stdout", theirs[1], ours[1]), ("stderr", theirs[2], ours[2])):
            for name, text in (("weir", x), ("ours", y)):
                with open(os.path.join(at, name), "wb") as f:
                    f.write(text)
            # Not `difflib`, which is quadratic in a listing of many thousand lines.
            d = subprocess.run(["diff", "-U1", "--label", "weir " + what, "--label", "ours " + what,
                                "weir", "ours"], cwd=at, capture_output=True).stdout
            for l in d.decode("utf-8", "replace").splitlines()[:14]:
                print("  " + l[:200])
    sys.stdout.flush()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ours", required=True)
    ap.add_argument("--weir", required=True)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--show", type=int, default=0)
    ap.add_argument("--first", type=int, default=0)
    ap.add_argument("--step", type=int, default=1)
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--minutes", type=float, default=float("inf"),
                    help="stop then, and count what was judged")
    ap.add_argument("--known", help="the lines known to differ")
    ap.add_argument("--bless", action="store_true", help="rewrite them")
    ap.add_argument("--again", help="a file of the lines to judge, instead of the lists")
    which = ap.add_mutually_exclusive_group()
    which.add_argument("--files", action="store_true", help="the lines that read one file, all of them")
    which.add_argument("--but-files", action="store_true", help="the others")
    ap.add_argument("names", nargs="*")
    a = ap.parse_args()
    wanted = lambda l: reads(l) if a.files else not reads(l) if a.but_files else True
    others = {l: m for l, m in read_marked(a.known).items() if not wanted(l)} if a.known else {}
    marks = {l: m for l, m in read_marked(a.known).items() if wanted(l)} if a.known else {}
    known = set(marks)
    judged, differ = set(), set()
    # A sample only notes a listed line that agrees: the whole run holds the list to what is.
    whole = a.step == 1
    if a.again:
        todo = sorted(read_marked(a.again))
    else:
        every, always = [l for l in lines(a.names) if wanted(l)], read_known(os.path.join(ROOT, "tests/selfhost_tool.d/always"))
        todo = [l for i, l in enumerate(every) if l in always or i >= a.first and (i - a.first) % a.step == 0]
    kept = Kept(a.weir)
    top = scratch()

    def one(job):
        i, line = job
        if reads(line):
            return line, read(line, a.weir, top, a.timeout), read(line, a.ours, top, a.timeout)
        dir = os.path.join(top, str(i))
        theirs = kept.run(line, dir, a.timeout)
        mine = run(line, a.ours, dir, a.timeout)
        subprocess.run(["chmod", "-R", "u+w", dir])
        shutil.rmtree(dir, ignore_errors=True)
        return line, theirs, mine

    end = time.monotonic() + 60 * a.minutes
    good, total, shown = collections.Counter(), collections.Counter(), 0
    missed = os.path.join(tempfile.gettempdir(), "tool-missed")
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool, open(missed, "w") as again:
        # What may take long starts first, or the others' end is spent waiting for one of them.
        first = sorted(range(len(todo)), key=lambda i: command(todo[i]) in ("check", "interface"))
        begun = {i: pool.submit(one, (i, todo[i])) for i in first}
        for line, theirs, ours in (begun[i].result() for i in range(len(todo))):
            c = command(line)
            total[c] += 1
            judged.add(line)
            if theirs == ours:
                good[c] += 1
            else:
                differ.add(line)
                again.write(line + "\n")
                again.flush()
                if shown < a.show and line not in known:
                    shown += 1
                    miss(line, theirs, ours)
            if time.monotonic() > end:
                pool.shutdown(cancel_futures=True)
                break
    for c in sorted(total):
        print(f"{c:<12} {good[c]}/{total[c]}")
    print(f"{'total':<12} {sum(good.values())}/{sum(total.values())}")
    shutil.rmtree(top, ignore_errors=True)
    if a.known:
        # A line that is in no list any more is stale too.
        judged |= known - set(lines([]))
        if a.bless:
            write_known(a.known, known - judged | differ | set(others), marks | others)
            return
        for line in sorted(differ - known):
            print(f"DRIFT {line}: the two differ")
        stale = known & judged - differ
        for line in sorted(stale):
            print(f"{'DRIFT' if whole else 'note:'} {line}: it no longer differs: take it out of {a.known}")
        unseen = sorted(l for l, mark in marks.items() if command(l) == "interface" and not mark)
        for line in unseen:
            print(f"DRIFT {line}: who looked for a hole behind it? End it in {a.known} with"
                  " `# less: <name>` or `# more: <name>` (scripts/selfhost_tool.py)")
        sys.exit(1 if differ - known or unseen or whole and stale else 0)


def read_known(path):
    with open(path) as f:
        return {l.rstrip("\n") for l in f if l.strip() and not l.startswith("#")}


MARK = re.compile(r" # (?:less|more): \w+$")


def read_marked(path):
    """The lines of `path`, each with who looked at it and what they say, or nothing."""
    out = {}
    for l in read_known(path):
        m = MARK.search(l)
        out[l[:m.start()] if m else l] = m[0] if m else ""
    return out


def write_known(path, those, marks):
    with open(path) as f:
        head = [l for l in f if l.startswith("#")]
    with open(path, "w") as f:
        f.writelines(head + [l + marks.get(l, "") + "\n" for l in sorted(those)])


if __name__ == "__main__":
    main()
