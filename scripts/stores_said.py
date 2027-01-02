#!/usr/bin/env python3
"""What a callee's `stores in` lines say, against what a run finds stored (R-Store clause 20).

usage: scripts/stores_said.py [count] [seed]          (WEIR=<binary>, default target/release/weir)

A caller follows what a callee may leave of one argument in another by these lines alone, so one
that says too little is a hole at every call (decision 17865's, before it was mended: `let t = (a, b);
swap(&mut *t.0, &mut *t.1)` said nothing). Each callee drawn takes three `&mut &mut [Int]` and a
holder, and joins some of them in one to three ways: by a store, `swap`, `replace`, a struct, a pair,
a closure, a generic callee, a handler, an earlier callee, under a condition or in a loop. It is run
on four arrays that differ, and what each parameter then leads to is read back: one that leads to
another's array must be named so. Fails, naming the callee, where it is not, or where fewer than one
in ten of the callees is accepted (the family would test little).
"""
import collections
import os
import random
import re
import subprocess
import sys
import tempfile

PARAMS = ["a", "b", "c", "h"]
AT = {"a": "*a", "b": "*b", "c": "*c", "h": "h.s"}
REF = {"a": "a", "b": "b", "c": "c", "h": "&mut h.s"}
HEAD = """use std::string::{println};
struct H { s: &mut [Int] }
struct Two { x: &mut &mut [Int], y: &mut &mut [Int] }
struct W { f: &mut [Int], g: &mut [Int] }
effect Keep {
    fn st(a: &mut &mut [Int], b: keep &mut &mut [Int]);
}
handler Store: shared for Keep {
    tail fn st(a, b) { *a = &mut **b }
}
fn gswap<T>(a: &mut T, b: &mut T) { swap(a, b) }
"""
SIG = "a: &mut &mut [Int], b: &mut &mut [Int], c: &mut &mut [Int], h: &mut H, p: Bool"
BATCH = 40


def body(rng, i):
    """What callee `i` does; an earlier one of its batch it may call."""

    def one(deep):
        x, y = rng.sample(PARAMS, 2)
        to, of, lent = AT[x], AT[y], f"&mut *{AT[y]}"
        ways = [
            f"{to} = {lent}",
            f"swap({REF[x]}, {REF[y]})",
            f"gswap({REF[x]}, {REF[y]})",
            f"{{ let _o = replace({REF[x]}, {lent}); }}",
            f"{{ let t = H {{ s: {lent} }}; {to} = t.s }}",
            f"if let [_, q @ ..] = {lent} {{ {to} = q }}",
            f"{{ with Store; Keep.st({REF[x]}, {REF[y]}) }}",
            f"{{ let w = W {{ f: &mut *{to}, g: {lent} }}; swap(&mut w.f, &mut w.g); {to} = w.f }}",
        ]
        if "h" not in (x, y):
            ways += [
                f"{{ let t = ({x}, {y}); swap(&mut *t.0, &mut *t.1) }}",
                f"{{ let t = Two {{ x: {x}, y: {y} }}; swap(&mut *t.x, &mut *t.y) }}",
                f"{{ let t = Two {{ x: {x}, y: {y} }}; *t.x = &mut **t.y }}",
                f"{{ let t = (Some({x}), Some({y})); if let (Some(u), Some(v)) = t {{ swap(u, v) }} }}",
            ]
        if deep < 2:
            inner = one(deep + 1)
            ways += [f"{{ let f = || {{ {inner} }}; f() }}", f"if p {{ {inner} }}", f"for _ in 0..2 {{ {inner} }}"]
        if i % BATCH:
            g = i - 1 - rng.randrange(i % BATCH)
            three = ", ".join(rng.sample(["a", "b", "c"], 3))
            ways.append(f"g{g}({three}, h, {rng.choice(['p', '!p'])})")
        return rng.choice(ways)

    return "; ".join(one(0) for _ in range(rng.choice([1, 1, 2, 3])))


def weir(*args):
    exe = os.environ.get("WEIR") or "target/release/weir"
    r = subprocess.run([exe, *args], capture_output=True, text=True, timeout=600)
    return r.stdout + r.stderr


def batch(seed, first, path):
    """The callees from `first` on that are accepted, and those whose lines say too little."""
    live = {i: body(random.Random(seed * 1_000_003 + i), i) for i in range(first, first + BATCH)}
    base = HEAD.count("\n") + 1
    while live:
        with open(path, "w") as f:
            f.write(HEAD + "".join(f"pub fn g{i}({SIG}) {{ {b} }}\n" for i, b in live.items()) + "fn main() {}\n")
        out, ids = weir("check", "--format", "short", path), list(live)
        lines = {int(n) - base for n in re.findall(r":(\d+):\d+: error\[", out)}
        bad = {ids[n] for n in lines if 0 <= n < len(ids)}
        if not bad:
            if lines or not re.search(r"(?m)^ok$", out):
                sys.exit(f"no verdict on the callees from {first}:\n{out[:2000]}")
            break
        live = {i: b for i, b in live.items() if i not in bad}
    if not live:
        return 0, []
    said, at = collections.defaultdict(set), None
    for line in weir("interface", path).split("\n"):
        if m := re.match(r"(?:pub )?fn (\w+)", line):
            at = m[1]
        elif m := re.match(r"  stores in (\w+): (.*)", line):
            said[at] |= {(m[1], x.strip()) for x in m[2].split(",")}
    runs = "".join(
        "    { let (x0, x1, x2, x3) = ([1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 4, 4, 4, 4, 4, 4]);"
        " let (a, b, c, h) = (&mut x0[..], &mut x1[..], &mut x2[..], H { s: &mut x3[..] });"
        f" g{i}(&mut a, &mut b, &mut c, &mut h, {p});"
        f' println(f"{i} {{a[0]}} {{b[0]}} {{c[0]}} {{h.s[0]}}") }};\n'
        for i in live
        for p in ("true", "false")
    )
    with open(path) as f:
        text = f.read()
    with open(path, "w") as f:
        f.write(text.replace("fn main() {}\n", f"fn main() with Panic, Stdout {{\n{runs}}}\n"))
    out = weir("run", "--unchecked", path)
    found = re.findall(r"(?<!\d)(\d+) ([1-4]) ([1-4]) ([1-4]) ([1-4])(?=\\n|\n|$)", out)
    if len(found) < 2 * len(live):
        sys.exit(f"{len(found)} of {2 * len(live)} runs of the callees from {first}:\n{out[-2000:]}")
    short = {}
    for i, *held in found:
        for to, n in zip(PARAMS, held):
            of = PARAMS[int(n) - 1]
            if of != to and not {(to, of), (to, "everything")} & said[f"g{i}"]:
                short[int(i), to, of] = live[int(i)]
    return len(live), list(short.items())


def main():
    count, seed = (int(x) for x in (sys.argv[1:] + ["4000", "1"][len(sys.argv) - 1 :])[:2])
    taken, short = 0, []
    with tempfile.TemporaryDirectory() as tmp:
        for first in range(0, count, BATCH):
            n, s = batch(seed, first, os.path.join(tmp, "callees.weir"))
            taken, short = taken + n, short + s
    for (i, to, of), b in short:
        print(f"callee {i} of seed {seed} stores in {to} of {of}, and its lines do not say so: {b}")
    if short:
        sys.exit(1)
    if taken * 10 < count:
        sys.exit(f"{taken} of {count} callees accepted: the family tests little")
    print("every line says what is stored")


main()
