#!/usr/bin/env python3
"""Mutation pass over the kernel model's dynamic and static checks (`just model-mutants`).

A soundness theorem `check p = [] → NeverStuck p` gets easier to prove when the semantics gets
stuck less, so a monitor deleted from `KW/Semantics.lean` leaves every proof building and says
less. Nothing but `model-diff`'s run comparison pins each stuck state to the interpreter's monitor;
this pass measures that: each mutant turns one `viol` of `KW/Semantics.lean` (or one `err`/`errMsg`
of `KW/Check.lean`) into a no-op, rebuilds `kw` in a copy of model/ (docs/agent/rules.md 37), and
reruns it over every case of the pinned fragment (model/inside.txt), checked and unchecked. A
mutant is killed when some case's output changes, unviable when it does not build, and survives
otherwise: a check no fragment case observes, owed a case or a reason (docs/commands.md).

Usage: model/mutants.py [--file semantics|check|both] [--jobs N] [--only LINE,...]
Exit 0 when no mutant survives, 1 when some does, 2 on a setup failure.
"""

import argparse
import concurrent.futures
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
MODEL = ROOT / "model"
LAKE = pathlib.Path.home() / ".elan" / "bin" / "lake"

# A site is a call of the check at the start of an expression: not a constructor (`.err`), not a
# longer name, not the definition itself.
TARGETS = {
    "semantics": (
        "KW/Semantics.lean",
        re.compile(r"(?<![.\w])(viol)(?=\s)(?!\s*\()"),
        {"viol": "violOff"},
        "def viol ",
        "def violOff {α : Type} [Inhabited α] (_ : Monitor) (_ : String) : M α := pure default\n",
    ),
    "check": (
        "KW/Check.lean",
        re.compile(r"(?<![.\w])(err|errMsg)(?=\s+(?!:=))"),
        {"err": "errOff", "errMsg": "errMsgOff"},
        "def err ",
        "def errOff (_ : String) (_ : Nat) : M Unit := pure ()\n"
        "def errMsgOff (_ : String) (_ : Nat) (_ : String) : M Unit := pure ()\n",
    ),
}


def masked(text):
    """`text` with comments and string literals blanked (newlines kept), so positions still match."""
    out, i, n, depth = list(text), 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if depth or two == "/-":
            if two == "/-":
                depth, step = depth + 1, 2
            elif two == "-/":
                depth, step = depth - 1, 2
            else:
                step = 1
            for k in range(i, min(i + step, n)):
                out[k] = out[k] if text[k] == "\n" else " "
            i += step
        elif two == "--":
            while i < n and text[i] != "\n":
                out[i] = " "
                i += 1
        elif text[i] == '"':
            out[i] = " "
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\":
                    out[i] = " "
                    i += 1
                if text[i] != "\n":
                    out[i] = " "
                i += 1
            if i < n:
                out[i] = " "
            i += 1
        else:
            i += 1
    return "".join(out)


def sites(text, pattern):
    """(line, col, name) of every call site in code, never in a comment, a string or a `def` line
    of the check itself."""
    out = []
    for n, line in enumerate(masked(text).split("\n"), 1):
        if re.match(r"\s*def (viol|err|errMsg) ", line):
            continue
        out.extend((n, m.start(1), m.group(1)) for m in pattern.finditer(line))
    return out


def mutate(text, define, extra, line, col, name, rename):
    """`text` with the site at (line, col) renamed to its no-op, the no-op defined after `define`."""
    lines = text.split("\n")
    s = lines[line - 1]
    assert s[col:].startswith(name), (line, col, name)
    lines[line - 1] = s[:col] + rename[name] + s[col + len(name):]
    out = "\n".join(lines)
    at = out.index(define)
    end = out.index("\n", at) + 1
    return out[:end] + extra + out[end:]


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def kw_outputs(kw, jsons, jobs):
    """Per case: `kw`'s checked output, then its unchecked run."""
    def one(j):
        data = j.read_bytes()
        a = subprocess.run([kw], input=data, capture_output=True).stdout
        b = subprocess.run([kw, "--unchecked"], input=data, capture_output=True).stdout
        return a + b"\0" + b
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        return dict(zip(jsons, ex.map(one, jsons)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--file", choices=["semantics", "check", "both"], default="semantics")
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--only", help="comma-separated site lines to mutate")
    args = ap.parse_args()
    weir = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target")) / "release" / "weir"
    if not weir.exists():
        print(f"model-mutants: no weir binary at {weir} (cargo build --release)", file=sys.stderr)
        return 2
    scratch = pathlib.Path(tempfile.mkdtemp(prefix="weir-model-mutants.", dir=os.environ.get("TMPDIR")))
    copy = scratch / "model"
    # A reflinked copy keeps `.lake`, so each mutant rebuilds only what imports the mutated file.
    subprocess.run(["cp", "-a", "--reflink=auto", str(MODEL), str(copy)], check=True)
    env = dict(os.environ, PATH=f"{LAKE.parent}:{os.environ['PATH']}")
    built = run([str(LAKE), "build", "kw"], cwd=copy, env=env)
    if built.returncode:
        print(f"model-mutants: the unmutated model does not build:\n{built.stdout}{built.stderr}", file=sys.stderr)
        return 2
    kw = copy / ".lake" / "build" / "bin" / "kw"

    jsons_dir = scratch / "json"
    jsons_dir.mkdir()
    jsons = []
    for case in (MODEL / "inside.txt").read_text().split():
        out = jsons_dir / (case.replace("/", "_") + ".json")
        # A surface case is pinned as `surface/<dir>/<file>` (model/diff.sh), under tests/surface/.
        path = ROOT / "tests" / (case if case.startswith("surface/") else f"corpus/{case}")
        r = subprocess.run([str(weir), "kernel", str(path)], capture_output=True)
        if r.returncode:
            print(f"model-mutants: `weir kernel` of {case} exited {r.returncode}: run `just model-diff`", file=sys.stderr)
            return 2
        out.write_bytes(r.stdout)
        jsons.append(out)
    base = kw_outputs(kw, jsons, args.jobs)

    chosen = ["semantics", "check"] if args.file == "both" else [args.file]
    only = {int(x) for x in args.only.split(",")} if args.only else None
    survived = 0
    for key in chosen:
        rel, pattern, rename, define, extra = TARGETS[key]
        src = (MODEL / rel).read_text()
        todo = [s for s in sites(src, pattern) if only is None or s[0] in only]
        print(f"{rel}: {len(todo)} sites", flush=True)
        tally = {"killed": 0, "survived": 0, "unviable": 0}
        for line, col, name in todo:
            t0 = time.monotonic()
            (copy / rel).write_text(mutate(src, define, extra, line, col, name, rename))
            b = run([str(LAKE), "build", "kw"], cwd=copy, env=env)
            if b.returncode:
                verdict, why = "unviable", ""
            else:
                got = kw_outputs(kw, jsons, args.jobs)
                moved = [j for j in jsons if got[j] != base[j]]
                verdict = "killed" if moved else "survived"
                why = f" ({len(moved)} cases, e.g. {moved[0].stem.replace('_', '/', 1)})" if moved else ""
            tally[verdict] += 1
            text = src.split("\n")[line - 1].strip()
            print(f"{verdict:>8}  {rel}:{line}  {text[:90]}{why}  [{time.monotonic() - t0:.0f}s]", flush=True)
        (copy / rel).write_text(src)
        survived += tally["survived"]
        print(f"{rel}: {tally['killed']} killed, {tally['survived']} survived, {tally['unviable']} unviable", flush=True)
    shutil.rmtree(scratch)
    return 1 if survived else 0


if __name__ == "__main__":
    sys.exit(main())
