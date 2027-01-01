#!/usr/bin/env python3
"""broken_loans.py WEIR… [--alone N] [--jobs N] [--seed N] [--files GLOB…]

Puts a read of a borrow that a write ended first into the body of every function of std/ and
selfhost/, and holds each WEIR to telling all of them: a function whose fault a check does not
tell is one it did not judge. All those of a file are put in at once, and the ones untold then are
asked again alone. `--alone N` (0) asks N more of each file alone, drawn by `--seed`: a check that
refuses for one fault only must name it too. The files are copies', under TMPDIR, each in its own place,
since a module's name says what it may hold; no tracked file is written. Exits 1 naming each function with a fault untold.
"""
import argparse
import concurrent.futures as cf
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tempfile
import threading

ROOT = pathlib.Path(__file__).resolve().parent.parent
FN = re.compile(
    r"^(?:    )?(?:pub |const |fallible |tail |raise |once |async )*fn (?:[^;{}]|\{[^{}\n]*\})*\{(?=\n)",
    re.M,
)
BROKEN = " let zza = [1u8, 2]; let zzr = &zza[0]; zza[0] = 5; let _zq = *zzr; "
# Text that is no code: a comment, a string with what it names in braces, a raw one, a character.
TEXT = re.compile(
    r"""//[^\n]*
    |f"(?:[^"\\{]|\\.|\{\{|\{(?:[^{}]|\{[^{}]*\})*\})*"
    |\bb?r(\#*)".*?"\1
    |"(?:[^"\\]|\\.)*"
    |'(?:[^'\\\n]|\\[^\n]+?)'""",
    re.S | re.X,
)
TOLD = re.compile(r":(\d+):\d+: error\[R-Loan\]: `zzr` holds")


def bodies(text):
    """Where the body of each function of `text` starts."""
    blank = TEXT.sub(lambda m: re.sub(r"[^\n]", "_", m[0]), text)
    return [m.end() for m in FN.finditer(blank)]


def line_of(text, at):
    return text.count("\n", 0, at) + 1


HERE = threading.local()


def tree_of(tmp):
    """This thread's copy of the sources."""
    if not hasattr(HERE, "tree"):
        HERE.tree = pathlib.Path(tempfile.mkdtemp(dir=tmp))
        for d in ("std", "selfhost"):
            shutil.copytree(ROOT / d, HERE.tree / d)
    return HERE.tree


def check(weir, tmp, name, text, at):
    """The lines told of `text` with a broken loan put in at each of `at`; None for a check that timed out."""
    out, last = [], 0
    for p in at:
        out += [text[last:p], BROKEN]
        last = p
    out.append(text[last:])
    tree = tree_of(tmp)
    (tree / name).write_text("".join(out))
    try:
        env = dict(os.environ, WEIR_ROOT=str(tree), WEIR_CHECK_CACHE="0")
        run = subprocess.run(
            [weir, "check", "--lib", "--format", "short", name],
            cwd=tree, env=env, capture_output=True, text=True, timeout=600,
        )
    except subprocess.TimeoutExpired:
        return None
    finally:
        (tree / name).write_text(text)
    return {int(n) for n in TOLD.findall(run.stdout + run.stderr)}


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("weir", nargs="+")
    a.add_argument("--alone", type=int, default=0)
    a.add_argument("--jobs", type=int, default=len(os.sched_getaffinity(0)))
    a.add_argument("--seed", type=int, default=1)
    a.add_argument("--files", nargs="+", default=["std/**/*.weir", "selfhost/**/*.weir"])
    a = a.parse_args()
    weirs = [str(pathlib.Path(w).resolve()) for w in a.weir]
    draw = random.Random(a.seed)
    with tempfile.TemporaryDirectory(prefix="broken-loans-") as tmp:
        jobs = []
        for f in sorted({f for g in a.files for f in ROOT.glob(g)}):
            text = f.read_text()
            at = bodies(text)
            if at:
                some = draw.sample(at, min(a.alone, len(at)))
                jobs += [(w, str(f.relative_to(ROOT)), text, at, some) for w in weirs]
        if not jobs:
            sys.exit("broken_loans: no function to put one in")

        def one(job):
            weir, name, text, at, some = job
            told = check(weir, tmp, name, text, at) or set()
            alone = {p for p in at if line_of(text, p) not in told} | set(some)
            untold = [p for p in sorted(alone) if line_of(text, p) not in (check(weir, tmp, name, text, [p]) or ())]
            return weir, name, len(at), [line_of(text, p) for p in untold]

        put, missed = 0, 0
        with cf.ThreadPoolExecutor(a.jobs) as pool:
            for weir, name, n, untold in pool.map(one, jobs):
                put += n
                missed += len(untold)
                for line in untold:
                    print(f"untold: {name}:{line} by {weir}")
    print(f"broken_loans: {put} put, {missed} untold")
    sys.exit(1 if missed else 0)


main()
