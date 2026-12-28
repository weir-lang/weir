#!/usr/bin/env python3
"""The A64 backend and its runtime on a real machine, against the interpreter's outcomes.

    scripts/arm64.py make --weir W --oracle R --out DIR [--sample K] [--jobs N]
    scripts/arm64.py run DIR [--under QEMU] [--times N] [--jobs N]

`make` runs anywhere the two `weir`s do. Of each program of tests/selfhost_native and of every Kth
accept case it asks R, the reference, what a run ends in and traces, or, of a program with threads,
every outcome `explore` finds; W, the self-hosted `weir`, compiles it for aarch64-linux without `-O`
and with it, by its own backend and by clang. `run` needs an aarch64 Linux and python3 alone. It runs
a program without threads once, its report being the reference's, and one with threads N times, each
ending in an outcome of `explore`'s: a fault of memory order shows there, and never under qemu on
x86-64.
"""
import argparse
import collections
import concurrent.futures
import glob
import json
import os
import re
import subprocess
import sys

FUEL = "3000000"
THREADS = re.compile(r"\bpar\[|: Threads\b")


def outcome(line):
    """A halt's place is told by the interpreter alone."""
    return line.rsplit('" at ', 1)[0] + '"' if line.startswith("outcome: halt ") and '" at ' in line else line


def report(text):
    return "\n".join(outcome(line) for line in text.splitlines())


def asked(oracle, words, path, seconds):
    # The CPU features a program asks for are x86-64's: aarch64 has none of them.
    env = {**os.environ, "WEIR_DEVICE": "sim", "WEIR_CPU": "none"}
    try:
        r = subprocess.run([oracle, *words, path], capture_output=True, env=env, timeout=seconds)
    except subprocess.TimeoutExpired:
        return None
    return r.stdout.decode("utf8", "replace")


def explored(oracle, path):
    """Every outcome of the program, or None where the search did not end."""
    text = asked(oracle, ["explore"], path, 20)
    if text is None or not re.search(r"^paths: \d+ \(all\), inconclusive: 0$", text, re.M):
        return None
    ends = re.findall(r"^  (.+): \d+ paths?$", text, re.M)
    return [outcome("outcome: " + e) for e in ends] or None


def expected(oracle, path, text):
    if THREADS.search(text):
        ends = explored(oracle, path)
        return ends and {"any": ends}
    said = asked(oracle, ["run", "--max-fuel", FUEL], path, 120)
    if said is None or not re.search(r"^outcome: (?!inconclusive|violation)", said, re.M):
        return None
    return {"report": report(said)}


def make(a):
    files = sorted(glob.glob("tests/selfhost_native/*.w") + glob.glob("tests/selfhost_native/*.weir"))
    files += sorted(glob.glob("tests/corpus/accept/*.w"))[:: a.sample]
    os.makedirs(a.out, exist_ok=True)
    count = collections.Counter()

    def one(numbered):
        n, path = numbered
        with open(path) as f:
            text = f.read()
        if not re.search(r"^(pub )?fn main\b", text, re.M):
            return "no main", []
        want = expected(a.oracle, path, text)
        if want is None:
            return "no outcome", []
        made = []
        # By the backend for the machine, and with `-O` by LLVM's clang too, where there is one.
        for flags, by in (([], "own"), (["-O"], "own"), (["-O"], "")):
            name = f"{n}{''.join(flags)}{'' if by else '-llvm'}"
            cmd = [a.weir, "build", "--unchecked", "--target", "aarch64-linux", *flags, path]
            env = {**os.environ, "WEIR_BACKEND": by}
            r = subprocess.run([*cmd, "-o", f"{a.out}/{name}"], capture_output=True, env=env, timeout=300)
            if r.returncode:
                why = r.stderr.decode("utf8", "replace").strip()
                if "nothing defines" in why:
                    return "wants a C library", []
                return "refused", [(path, why[:300])]
            made.append({"program": path, "binary": name, **want})
        return "made", made

    programs = []
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        for how, got in pool.map(one, enumerate(files)):
            count[how] += 1
            if how == "made":
                programs += got
            elif got:
                print(f"refused {got[0][0]}: {got[0][1]}")
    with open(f"{a.out}/programs.json", "w") as f:
        json.dump(programs, f, indent=1)
    print(f"arm64: made {len(programs)} binaries; {dict(count)}")
    return 0 if count["made"] and not count["refused"] else 1


def judged(a, p):
    """What is wrong with the program, or None."""
    path = os.path.abspath(f"{a.dir}/{p['binary']}")
    cmd = [*([a.under] if a.under else []), path]
    threads = "any" in p
    env = {**os.environ, "WEIR_DEVICE": "sim", "WEIR_RT": "--report" if threads else "--sequential-par --report"}
    for i in range(a.times if threads else 1):
        try:
            r = subprocess.run(cmd, capture_output=True, env=env, timeout=60, stdin=subprocess.DEVNULL, cwd=a.dir)
        except subprocess.TimeoutExpired:
            return f"run {i + 1} never ends"
        said = report(r.stdout.decode("utf8", "replace"))
        ends = [line for line in said.splitlines() if line.startswith("outcome: ")]
        right = len(ends) == 1 and ends[0] in p["any"] if threads else said == p["report"]
        if not right:
            want = p["any"] if threads else p["report"][-400:]
            err = r.stderr.decode("utf8", "replace")[-300:]
            return f"run {i + 1}, exit {r.returncode}\n  got  {said[-400:]!r}\n  want {want!r}\n  {err}"
    return None


def run(a):
    with open(f"{a.dir}/programs.json") as f:
        programs = json.load(f)
    for p in programs:
        os.chmod(f"{a.dir}/{p['binary']}", 0o755)
    bad = 0
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        for p, wrong in zip(programs, pool.map(lambda p: judged(a, p), programs)):
            if wrong:
                bad += 1
                print(f"WRONG {p['program']} {p['binary']}: {wrong}")
    threads = sum("any" in p for p in programs)
    print(f"arm64: {len(programs)} binaries, {threads} of them with threads run {a.times} times; {bad} wrong")
    return 1 if bad or not programs else 0


def main():
    top = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    subs = top.add_subparsers(required=True)
    m = subs.add_parser("make")
    m.add_argument("--weir", required=True)
    m.add_argument("--oracle", required=True)
    m.add_argument("--out", required=True)
    m.add_argument("--sample", type=int, default=1)
    m.add_argument("--jobs", type=int, default=os.cpu_count())
    m.set_defaults(do=make)
    r = subs.add_parser("run")
    r.add_argument("dir")
    r.add_argument("--under", help="an emulator to run each binary by")
    r.add_argument("--times", type=int, default=100)
    r.add_argument("--jobs", type=int, default=os.cpu_count())
    r.set_defaults(do=run)
    a = top.parse_args()
    return a.do(a)


if __name__ == "__main__":
    sys.exit(main())
