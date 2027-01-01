#!/usr/bin/env python3
"""The interpreter against lua5.4, script by script: what each prints, what it ends in and its status.

    bench/lua/differential.py ./lua                      generated programs 0 to 300
    bench/lua/differential.py ./lua --seeds 0 3000       those from 0 up to 3000
    bench/lua/differential.py ./lua --eager              collecting at every instruction that may
    bench/lua/differential.py ./lua --mutate             sources with a token or two changed
    bench/lua/differential.py ./lua FILE.lua...          these scripts, compared exactly

A program that differs is kept under $OUT (default target/lua) and its first line that differs is
shown. Exit status: 0 when none does. The reference is `lua5.4`, or $LUA.

Differences of wording that Lua leaves open are made one before generated programs are compared: the
name of an operand, an address, which of two operands a message names first.
"""
import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

import generate

LUA = os.environ.get("LUA", "lua5.4")
OUT = Path(os.environ.get("OUT", "target/lua"))
# Programs known to differ, with good reason.
KNOWN = {295: "sorts values whose order contradicts itself: which are compared is the sort's own affair"}

TOKENS = ["end", "=", "(", ")", "then", "local ", "goto x", "::x::", "...", "}", '"', "[[", "0x", "1e",
          "::", "break ", "return ", "<const>", "~", "\\", "@", "function ", "~=", "--[["]


def run(command, stdin=b""):
    try:
        p = subprocess.run(command, input=stdin, capture_output=True, timeout=60,
                           env={**os.environ, "TZ": "UTC"})
    except subprocess.TimeoutExpired:
        return None
    error = re.sub(rb"^[^ ]*lua[^ ]*: ", b"", p.stderr.split(b"\n")[0])
    return p.stdout, error, p.returncode


def one_wording(s):
    """`s` with the texts that may differ made the same."""
    for pattern, by in [
        (rb" \((?:local|global|field|upvalue|method|constant) '[^']*'\)", b""),
        (rb"-nan", b"nan"),
        (rb"0x[0-9a-f]{8,}", b"ADDRESS"),
        (rb"[^\"' :]*lua:(\d+): ", rb"L\1: "),
        (rb'"?(?:L\d+: )?table index is (nil|NaN)"?', rb"index is \1"),
        (rb"L\d+: bad argument #\d+ to .m(?:in|ax). .number expected, got \w+.", b"cannot compare"),
        (rb"(?:L\d+: )?attempt to compare (?:two \w+ values|\w+ with \w+)", b"cannot compare"),
        (rb" expected, got (?:number|no value)\)", b" expected)"),
    ]:
        s = re.sub(pattern, by, s)
    return s


def difference(ours, theirs, wording):
    if theirs is None or ours is None:
        return None if ours is theirs else "one of the two does not end"
    out, error, status = ours
    if wording:
        ours = (one_wording(out), one_wording(error), status)
        theirs = (one_wording(theirs[0]), one_wording(theirs[1]), theirs[2])
    if ours == theirs:
        return None
    a, b = ours[0].split(b"\n") + [ours[1]], theirs[0].split(b"\n") + [theirs[1]]
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return f"line {i + 1}\n  weir {x[:200].decode('latin1')}\n  lua  {y[:200].decode('latin1')}"
    return f"status {ours[2]} for {theirs[2]}, or more lines"


def mutated(seed):
    r = generate.random.Random(seed)
    source = generate.program(seed, 2)
    head, body = source[:len(generate.PRE)], source[len(generate.PRE):]
    words = re.findall(r'"(?:\\.|[^"\\])*"|\w+|[^\w\s]|\s+', body)
    for _ in range(r.choice([1, 1, 2])):
        i = r.randrange(len(words))
        k = r.random()
        if k < .4:
            del words[i]
        elif k < .7:
            words.insert(i, r.choice(TOKENS))
        elif k < .9:
            words[i] = words[r.randrange(len(words))]
        else:
            words = words[:i]
    return head + "".join(words)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("interpreter")
    p.add_argument("scripts", nargs="*")
    p.add_argument("--seeds", nargs=2, type=int, default=(0, 300))
    p.add_argument("--eager", action="store_true")
    p.add_argument("--mutate", action="store_true")
    a = p.parse_args()
    ours = [a.interpreter] + (["--eager"] if a.eager else [])
    OUT.mkdir(parents=True, exist_ok=True)
    bad = 0
    if a.scripts:
        names = a.scripts
    else:
        names = range(*a.seeds)
    for name in names:
        if a.scripts:
            path = name
        else:
            path = str(OUT / f"{os.getpid()}.lua")
            Path(path).write_text(mutated(name) if a.mutate else generate.program(name))
        stdin = b"12.5 abc\ndef\nlast"
        mine, theirs = run(ours + [path], stdin), run([LUA, path], stdin)
        if a.mutate and theirs and theirs[2] and mine and mine[2] == theirs[2]:
            # Both refuse it, or fail: the words are each parser's own.
            continue
        why = difference(mine, theirs, not a.scripts)
        if why and not a.mutate and not a.scripts and name in KNOWN:
            print(f"{name}: {KNOWN[name]}")
        elif why:
            bad += 1
            if not a.scripts:
                kept = OUT / f"differs-{name}.lua"
                os.replace(path, kept)
                path = kept
            print(f"{path}: {why}")
    print(f"{len(names)} programs, {bad} differ")
    sys.exit(bad != 0)


if __name__ == "__main__":
    main()
