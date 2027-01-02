#!/usr/bin/env python3
"""Fuzzes `weir build --lib` (docs/core.md R-ExportHandle, docs/systems.md §29).

    python3 tests/export_fuzz/run.py --seed 0 --count 200 --minutes 60 --weir target/release/weir \\
        --weir target/selfhost/weir --keep /var/tmp/found

Each seed is a library and a C host (make.py). Each `weir` builds it `shared` and `static`; the host is run
plain with the one and under AddressSanitizer with the other, and where it has threads under
ThreadSanitizer, with a library that is compiled for it. Then once more for each call that the library
has to refuse, which ends it in the host's hook. The headers of two `weir`s are compared byte for byte.

A case that fails is made smaller by taking calls, threads and exports out of it while it fails the same
way, and is kept as `<keep>/<seed>/`: its case (`--replay <case.json>` runs it again), the library, the
host, and what was seen. Exit 1 where one failed. TMPDIR says where the work is done.
"""

import argparse
import concurrent.futures
import copy
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import make  # noqa: E402

CC = os.environ.get("CC", "clang")
# Seconds for one command: what hangs is ended, what is slow on a busy host is not.
LIMIT = 600
WARN = ["-Wall", "-Wextra", "-Werror", "-Wno-unused-function", "-Wno-tautological-compare"]
# How the host is run: the library's kind and flags, the host's, and its link's. ThreadSanitizer sees the
# library alone: that one thread's handle is another's next has to be in order by what the library does.
WAYS = {
    "plain": ("shared", [], ["-O1"], []),
    "address": ("static", [], ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"], []),
    "thread": ("shared", ["--tsan"], ["-O1"], ["-fsanitize=thread"]),
}
ENV = {
    **os.environ,
    "ASAN_OPTIONS": "exitcode=66:abort_on_error=0",
    "UBSAN_OPTIONS": "exitcode=66",
    "TSAN_OPTIONS": "exitcode=66:halt_on_error=1:report_thread_leaks=0",
    # Each program is another: nothing kept is of use.
    "WEIR_CHECK_CACHE": "0",
}


class Seen(Exception):
    """What was wrong, in one line that two runs of one fault share, and all that was said."""

    def __init__(self, what, said=""):
        super().__init__(what)
        self.what, self.said = what, said


def run(cmd, cwd):
    try:
        p = subprocess.run(cmd, cwd=cwd, env=ENV, capture_output=True, text=True, errors="replace", timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return None, ""
    return p.returncode, p.stdout + p.stderr


def first(text):
    """The line of `text` that says what it is, its numbers left out."""
    lines = text.splitlines()
    said = next((l for l in lines if re.search(r"FAIL|error|ERROR|WARNING: Thread|halt|panicked", l)), lines[0] if lines else "")
    return re.sub(r"0x[0-9a-f]+|-?\d+", "N", said)[:200]


def tried(c, weirs, ways, dir, built):
    """Builds and runs the case `c` in `dir`: how many calls the library refused as it has to, and how
    many answers were compared. `built`: what was built where, to leave be. `Seen` where anything is not as it has to be."""
    os.makedirs(dir, exist_ok=True)
    for name, text in ((f"{make.LIB}.weir", make.weir(c)), ("host.c", make.host(c)), ("host.h", open(os.path.join(HERE, "host.h")).read())):
        with open(os.path.join(dir, name), "w") as f:
            f.write(text)
    headers, refused, compared = [], 0, 0
    for w, weir in enumerate(weirs):
        for way in ways:
            kind, flags, cflags, linked = WAYS[way]
            if way == "thread" and not c["threads"]:
                continue
            at = os.path.join(dir, f"{w}-{way}")
            os.makedirs(at, exist_ok=True)
            out = os.path.join(at, f"lib{make.LIB}.{'so' if kind == 'shared' else 'a'}")
            header = os.path.join(at, f"{make.LIB}.h")
            fast = ["-O"] if c["fast"] else []
            cmd = [weir, "build", *fast, *flags, "--lib", kind, "--header", header, "-o", out, f"{make.LIB}.weir"]
            # A smaller script has the library it had.
            whole = json.dumps([cmd, make.weir(c)])
            if built.get(at) != whole:
                code, said = run(cmd, dir)
                if code != 0:
                    raise Seen(f"{w}-{way}: weir build exit {code}: {first(said)}", said)
                built[at] = whole
            with open(header, "rb") as f:
                headers.append((w, way, f.read()))
            if headers[-1][2] != headers[0][2]:
                raise Seen(f"{w}-{way}: another header than {headers[0][0]}-{headers[0][1]}")
            if way == "plain":
                for cc in (["-x", "c", "-std=c99"], ["-x", "c++", "-std=c++17"]):
                    code, said = run([CC, *cc, "-fsyntax-only", "-Wall", "-Wextra", "-pedantic", "-Werror", "-Wno-pragma-once-outside-header", header], dir)
                    if code != 0:
                        raise Seen(f"header by {cc[-1]}: {first(said)}", said)
            to = os.path.join(at, "host")
            code, said = run([CC, *cflags, *WARN, "-pthread", f"-I{at}", "-I.", "-c", "host.c", "-o", f"{to}.o"], dir)
            if code == 0:
                code, said = run([CC, *cflags, *linked, "-pthread", f"{to}.o", out, "-Wl,-rpath,$ORIGIN", "-o", to], dir)
            if code != 0:
                raise Seen(f"the host does not compile: {first(said)}", said)
            if "foreign(\"" in make.host(c):
                # Another library, that only has the same functions: a copy is one to the loader.
                other = os.path.join(at, "other.so")
                if kind == "shared":
                    shutil.copy(out, other)
                else:
                    code, said = run([weir, "build", "--lib", "shared", "-o", other, f"{make.LIB}.weir"], dir)
                    if code != 0:
                        raise Seen(f"{w}-{way}: weir build of another exit {code}: {first(said)}", said)
            for n in range(c["wrongs"] + 1):
                if n and f"wrong_{n}(" not in make.host(c):
                    continue
                code, said = run(["./host", str(n)], at)
                # A call that had nothing to work on was not made, and the run ends as any.
                if code not in ((0, 3) if n else (0,)):
                    how = "hangs" if code is None else f"exit {code}"
                    raise Seen(f"{w}-{way}: run {'of a wrong call' if n else ''} {how}: {first(said)}", said)
                if said:
                    raise Seen(f"{w}-{way}: says {first(said)}", said)
                refused += code == 3
                if n == 0:
                    with open(os.path.join(at, "compared")) as f:
                        compared += int(f.read())
    return refused, compared


def failing(c, weirs, ways, dir, built):
    try:
        tried(c, weirs, ways, dir, built)
    except Seen as s:
        return s
    return None


def scripts(c):
    """Each list of calls in `c`, the outer ones first."""
    todo = [c["before"], *c["threads"], c["after"]]
    while todo:
        ops = todo.pop(0)
        yield ops
        todo += [op["inner"] for op in ops if op.get("inner")]


def shrunk(c, seen, weirs, ways, dir, until):
    """`c` with all taken out that it fails the same without, as far as the time goes."""
    tag = re.match(r"(\d+)-(\w+):", seen.what)
    if tag and "another header" not in seen.what:
        # The one build it is seen in.
        weirs, ways = [weirs[int(tag[1])]], [tag[2]]

    built = {}

    def same(d):
        if time.time() > until:
            return False
        s = failing(d, weirs, ways, dir, built)
        return s is not None and re.sub(r"^\d+-", "", s.what) == re.sub(r"^\d+-", "", seen.what)

    if not same(c):
        return c
    d = {**c, "rounds": 1}
    if same(d):
        c = d
    going = True
    while going:
        going = False
        for i in reversed(range(len(c["threads"]))):
            d = copy.deepcopy(c)
            del d["threads"][i]
            if same(d):
                c, going = d, True
        k = 0
        while k < len(list(scripts(c))):
            step = len(list(scripts(c))[k])
            while step:
                i = 0
                while i < len(list(scripts(c))[k]):
                    d = copy.deepcopy(c)
                    del list(scripts(d))[k][i : i + step]
                    if same(d):
                        c, going = d, True
                    else:
                        i += step
                step //= 2
            k += 1
        for i in reversed(range(len(c["exports"]))):
            d = copy.deepcopy(c)
            del d["exports"][i]
            if same(d):
                c, going = d, True
    return c


def one(seed, c, args):
    """Runs a case, and keeps it where it fails: what was seen, or what was counted."""
    dir = tempfile.mkdtemp(prefix=f"export-fuzz-{seed}-")
    try:
        try:
            return None, tried(c, args.weir, args.ways, dir, {})
        except Seen as s:
            seen = s
        if args.keep:
            least = shrunk(c, seen, args.weir, args.ways, os.path.join(dir, "less"), time.time() + 60 * args.shrink)
            to = os.path.join(args.keep, str(seed))
            os.makedirs(to, exist_ok=True)
            for name, text in (("case.json", json.dumps(least)), (f"{make.LIB}.weir", make.weir(least)), ("host.c", make.host(least)), ("seen.txt", f"{seen.what}\n\n{seen.said}")):
                with open(os.path.join(to, name), "w") as f:
                    f.write(text)
        return seen, (0, 0)
    finally:
        shutil.rmtree(dir, ignore_errors=True)


def main():
    p = argparse.ArgumentParser(description="Fuzzes the libraries of `weir build --lib`.")
    p.add_argument("--seed", type=int, default=0, help="the first seed")
    p.add_argument("--count", type=int, default=20, help="how many seeds")
    p.add_argument("--minutes", type=float, default=60, help="no seed is begun after")
    p.add_argument("--weir", action="append", required=True, help="a `weir`; again for each other")
    p.add_argument("--jobs", type=int, default=max(1, min(8, len(os.sched_getaffinity(0)))))
    p.add_argument("--ways", type=lambda s: s.split(","), default=list(WAYS), help="of plain, address and thread")
    p.add_argument("--keep", help="the directory for what fails")
    p.add_argument("--shrink", type=float, default=5, help="minutes for making one smaller")
    p.add_argument("--replay", help="a kept case.json, in place of seeds")
    args = p.parse_args()
    args.weir = [os.path.abspath(w) if os.sep in w else shutil.which(w) or w for w in args.weir]
    if not set(args.ways) <= set(WAYS):
        p.error(f"--ways is of {', '.join(WAYS)}")
    if args.replay:
        with open(args.replay) as f:
            c = json.load(f)
        work = {c["seed"]: c}
        args.keep = None
    else:
        work = dict.fromkeys(range(args.seed, args.seed + args.count))
    until = time.time() + args.minutes * 60
    ran, bad, refused, compared = 0, 0, 0, 0

    def job(seed):
        if time.time() > until:
            return seed, False, (None, (0, 0))
        return seed, True, one(seed, work[seed] or make.case(seed), args)

    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        for done in concurrent.futures.as_completed([pool.submit(job, s) for s in work]):
            seed, was, (seen, counts) = done.result()
            ran += was
            refused += counts[0]
            compared += counts[1]
            if seen:
                bad += 1
                print(f"seed {seed}: {seen.what}", flush=True)
                if not args.keep:
                    print(seen.said[:4000])
    print(f"{ran} seeds, {bad} failed; {compared} answers compared, {refused} wrong calls refused")
    return 1 if bad or not (compared and refused) else 0


if __name__ == "__main__":
    sys.exit(main())
