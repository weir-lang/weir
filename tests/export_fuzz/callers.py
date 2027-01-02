#!/usr/bin/env python3
"""Fuzzes what Weir code may hand an `export "C" fn` (docs/core.md R-Home clause 2, W-Export clause 3).

    python3 tests/export_fuzz/callers.py --seed 0 --count 200 --minutes 60 --weir target/release/weir \\
        --weir target/selfhost/weir --keep /var/tmp/found

What an export's signature leaves out of a type's home is the heap's, to its callers as to its body. Each
seed is one program whose calls are all right and some that differ from it in one call: a value of an
arena, one whose region the caller does not know, or one value twice. Each `weir` has to accept the first,
which has to answer what the model here does, interpreted and built, with nothing for AddressSanitizer;
and it has to refuse each other one at the line of that call. Exit 1 where one does not.
"""

import argparse
import concurrent.futures
import glob
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time

LIMIT = 600
ENV = {**os.environ, "WEIR_CHECK_CACHE": "0"}
RULES = {"W-Type", "R-Home", "R-Escape", "R-Loan", "R-Bound"}
CC = os.environ.get("CC", "clang")

# What crosses: how it is made from numbers, and where they are in it.
KINDS = {
    "Buf": ("Buf<i64>{}", "Buf::from_slice(&[{}])", "{}"),
    "Row": ("Row{}", "Row {{ v: Buf::from_slice(&[{}]), n: 0 }}", "{}.v"),
    "Of": ("Of<Buf<i64>{}>", "Of {{ v: Buf::from_slice(&[{}]) }}", "{}.v"),
    "Nest": ("Buf<Buf<i64>{0}>{0}", "nest{1}(&[{2}])", "{}"),
    "Bag": ("Bag{}", "Bag {{ v: Buf::from_slice(&[{}]) }}", "{}.v"),
}


def typed(kind, region):
    at = f" in {region}" if region else ""
    return KINDS[kind][0].format(at, at)


class Export:
    """One export: its parameters, each a kind and whether its home is written, and what it does."""

    def __init__(self, r, n, marked):
        self.name = f"x{n}"
        self.op = r.choice(["swap", "swap", "sum", "push", "take", "move", "scalars"] + ["eat", "make", "pass"] * marked)
        kind = r.choice(["Buf", "Row", "Of", "Nest"] + ["Bag"] * marked)
        if self.op in ("eat", "make", "pass"):
            kind = "Bag"
        if self.op == "move":
            kind = "Nest"
        self.kinds = {"swap": [kind, kind], "sum": [kind], "push": [kind], "take": [kind, kind], "move": ["Nest", "Buf"], "scalars": [], "eat": ["Bag", "Bag"], "make": [], "pass": ["Bag"]}[self.op]
        # The home that the signature leaves out is the heap all the same.
        self.homes = [r.choice(["", "", "heap"]) for _ in self.kinds]
        self.result = r.choice(["", "heap"])
        # Through another function, which says `in heap`.
        self.deep = r.random() < 0.6

    def text(self):
        k = self.kinds
        t = [typed(a, h) for a, h in zip(k, self.homes)]
        heap = [typed(a, "heap") for a in k]
        v = [KINDS[a][2] for a in k] + ["{}"]
        name, op = self.name, self.op
        row = " with Alloc in heap"
        if op == "scalars":
            return f'export "C" fn {name}(s: &[i64], n: i64) -> i64 {{ let z = n; for x in s {{ z +%= *x }}; z }}\n'
        if op == "make":
            return f'export "C" fn {name}(n: i64) -> {typed("Bag", self.result)}{row} {{ let b: Bag in heap = Bag {{ v: Buf::from_slice(&[n]) }}; b }}\n'
        if op == "pass":
            return f'export "C" fn {name}(s: {t[0]}) -> {typed("Bag", self.result)} {{ s }}\n'
        if op == "sum":
            inner = "let z = 0i64; for b in s { for x in b { z +%= *x } }; z" if k[0] == "Nest" else f"let z = 0i64; for x in &{v[0].format('s')} {{ z +%= *x }}; z"
            if k[0] == "Buf":
                inner = "let z = 0i64; for x in s { z +%= *x }; z"
            return f'export "C" fn {name}(s: &{t[0]}) -> i64 {{ {inner} }}\n'
        does = {
            "swap": ("s: &mut {0}, o: &mut {1}", "swap(s, o)", ""),
            "push": ("s: &mut {0}, n: i64", "s.push(Buf::from_slice(&[n]))" if k[0] == "Nest" else f"{v[0].format('s')}.push(n)", row),
            "take": ("s: &mut {0}, o: &mut {1}", f"{v[1].format('o')} = replace(&mut {v[0].format('s')}, Buf::new())" if k[0] not in ("Nest", "Buf") else "*o = replace(s, Buf::new())", row),
            "move": ("s: &mut {0}, o: &mut {1}", "if let Some(b) = s.pop() { *o = b }", row),
            "eat": ("s: {0}, o: &mut {1}", "*o = s", row),
        }[op]
        args = {"push": "s, n"}.get(op, "s, o")
        # A body whose parameters leave their home out reaches the heap's `Alloc` through this one.
        helper = f"fn {name}_in({does[0].format(*heap)}){does[2]} {{ {does[1]} }}\n"
        if op == "swap" and not self.deep and self.homes[0] == self.homes[1]:
            return f'export "C" fn {name}({does[0].format(*t)}) {{ {does[1]} }}\n'
        return f'{helper}export "C" fn {name}({does[0].format(*t)}){does[2]} {{ {name}_in({args}) }}\n'


def folded(h, xs):
    for x in xs:
        h = (h * 31 + x) % (1 << 64)
    return h


class Program:
    """The program of a seed: its exports, its values by name, and the calls in order. What a value holds
    is known here, so what the whole answers is."""

    def __init__(self, seed, marked):
        r = self.r = random.Random(seed)
        self.seed, self.marked = seed, marked
        self.exports = [Export(r, i, marked) for i in range(r.randint(4, 9))]
        kinds = ["Buf", "Row", "Of", "Nest"] + ["Bag"] * marked
        self.held = {}
        self.decls = {"heap": [], "a": []}
        self.hash = 7
        n = 0
        for region in ("heap", "a"):
            for kind in kinds:
                for _ in range(2):
                    xs = [r.randint(-99, 99) for _ in range(r.randint(1, 4))]
                    name = f"{region[0]}{n}"
                    n += 1
                    self.held[name] = (kind, region, [[x] for x in xs] if kind == "Nest" else xs)
                    made = ", ".join(f"{x}i64" for x in xs)
                    how = KINDS[kind][1]
                    how = f"nest_{region}(&[{made}])" if kind == "Nest" else how.format(made)
                    self.decls[region].append(f"let {name}: {typed(kind, region)} = {how};")
        self.before = [self.call(False) for _ in range(r.randint(2, 6))]
        self.within = [self.call(True) for _ in range(r.randint(4, 14))]
        self.wrongs = [w for w in (self.wrong() for _ in range(8)) if w]

    def pick(self, kind, region, but=()):
        names = [n for n, (k, at, _) in self.held.items() if k == kind and at == region and n not in but]
        return self.r.choice(names) if names else None

    def fold(self, xs):
        self.hash = folded(self.hash, xs)

    def call(self, within):
        """A right call, done in the model too."""
        r = self.r
        e = r.choice(self.exports)
        if e.op == "scalars":
            # A view has no home: an arena's numbers are lent as any.
            name = self.pick("Buf", r.choice(["heap", "a"]) if within else "heap")
            k = r.randint(-9, 9)
            self.fold([k + sum(self.held[name][2])])
            return f"h = fold(h, {e.name}({name}.as_slice(), {k}i64));"
        names = []
        for k in e.kinds:
            names.append(self.pick(k, "heap", names))
        text = self.done(e, names)
        return text

    def route(self, e, args, kinds, ways=("", "", "let", "closure", "generic", "typed")):
        """The call by one of the ways a function is called."""
        r = self.r
        way = r.choice(ways)
        if way == "let":
            return f"{{ let g = {e.name}; g({', '.join(args)}) }}"
        if way == "closure" and e.op != "push" and e.op != "eat" and "&mut" not in "".join(args):
            return f"{{ let g = || {e.name}({', '.join(args)}); g() }}"
        if way in ("generic", "typed") and e.op == "swap":
            return f"{'by' if way == 'generic' else 'on'}_{kinds[0]}({e.name}, {', '.join(args)})"
        return f"{e.name}({', '.join(args)})"

    def done(self, e, names):
        held, r = self.held, self.r
        val = [held[n][2] for n in names]
        flat = lambda v: [x for b in v for x in b] if v and isinstance(v[0], list) else v

        def put(n, v):
            held[n] = (*held[n][:2], v)

        if e.op == "swap":
            put(names[0], val[1]), put(names[1], val[0])
            return self.route(e, [f"&mut {n}" for n in names], e.kinds) + ";"
        if e.op == "sum":
            self.fold([sum(flat(val[0]))])
            return f"h = fold(h, {self.route(e, [f'&{names[0]}'], e.kinds)});"
        if e.op == "push":
            k = r.randint(-9, 9)
            put(names[0], val[0] + [[k] if e.kinds[0] == "Nest" else k])
            return f"{self.route(e, [f'&mut {names[0]}', f'{k}i64'], e.kinds)};"
        if e.op == "take":
            put(names[1], val[0]), put(names[0], [])
            return f"{self.route(e, [f'&mut {n}' for n in names], e.kinds)};"
        if e.op == "move":
            if val[0]:
                put(names[1], val[0][-1]), put(names[0], val[0][:-1])
            return f"{self.route(e, [f'&mut {n}' for n in names], e.kinds)};"
        if e.op == "make":
            k = r.randint(-9, 9)
            to = self.pick("Bag", "heap")
            put(to, [k])
            return f"{to} = {e.name}({k}i64);"
        if e.op == "pass":
            return f"{names[0]} = {e.name}({names[0]});"
        # `eat`: another takes the place of the one it had.
        k = r.randint(-9, 9)
        put(names[1], [k])
        return f"{{ let t: Bag in heap = Bag {{ v: Buf::from_slice(&[{k}i64]) }}; {e.name}(t, &mut {names[1]}) }};"

    def wrong(self):
        """A call to put after the last in the arena, and the functions it asks for."""
        r = self.r
        made = [e for e in self.exports if e.op in ("make", "pass")]
        if made and r.random() < 0.25:
            # What is answered is the heap's too, and no arena's.
            e = r.choice(made)
            mine, given = self.pick("Bag", "a"), "1i64" if e.op == "make" else self.pick("Bag", "heap")
            return "wrong_result", "", f"{mine} = {e.name}({given});"
        es = [e for e in self.exports if e.kinds]
        if not es:
            return None
        e = r.choice(es)
        at = r.randrange(len(e.kinds))
        names = []
        for k in e.kinds:
            names.append(self.pick(k, "heap", names))
        how = r.choice(["arena", "arena", "named", "unnamed", "twice"])
        by = ["&" if e.op == "sum" else "&mut "] * len(names)
        if e.op in ("eat", "pass"):
            by[0] = ""
        if how == "twice":
            if len(names) < 2 or e.kinds[0] != e.kinds[1] or by[0] == "":
                return None
            args = [by[0] + names[0], by[1] + names[0]]
        else:
            # The arena's own, or one whose home the caller cannot know: a parameter's.
            k = e.kinds[at]
            mine = self.pick(k, "a")
            args = [b + n for b, n in zip(by, names)]
            args[at] = by[at] + mine
        args += ["1i64"] if e.op == "push" else []
        drops = "let _ = " if e.op in ("sum", "pass") else ""
        if how in ("arena", "twice"):
            # What differs is the call alone, whichever way it is made.
            return f"wrong_{how}", "", f"{drops}{self.route(e, args, e.kinds)};"
        region = "r" if how == "named" else ""
        params = [f"p{i}: {b.strip()}{' ' if b.strip() == '&mut' else ''}{typed(k, region if i == at else 'heap')}" for i, (b, k) in enumerate(zip(by, e.kinds))]
        inner = ", ".join([f"p{i}" for i in range(len(names))] + (["1i64"] if e.op == "push" else []))
        row = " with Alloc in heap" if e.op not in ("swap", "sum", "pass") else ""
        fn = f"fn through{'<r>' if region else ''}({', '.join(params)}){row} {{ {drops}{e.name}({inner}); }}\n"
        return f"wrong_{how}", fn, f"through({', '.join(args[: len(names)])});"

    def text(self, wrong=None):
        """The program, or with `wrong` of it; the line that has to be refused."""
        out = "use std::buf::{Buf};\n\nstruct Row { v: Buf<i64>, n: i64 }\nstruct Of<T: owned> { v: T }\n"
        if self.marked:
            out += 'export "C" struct Bag { v: Buf<i64> }\nexport "C" fn bag_end(_b: Bag) with Alloc {}\n'
        out += "fn fold(h: u64, x: i64) -> u64 { h *% 31 +% x.wrap::<u64>() }\n"
        out += "fn all(h: u64, s: &[i64]) -> u64 { let z = h; for x in s { z = fold(z, *x) }; z }\n"
        out += "fn nest_heap(s: &[i64]) -> Buf<Buf<i64> in heap> in heap with Alloc in heap { let n: Buf<Buf<i64> in heap> in heap = Buf::new(); for x in s { n.push(Buf::from_slice(&[*x])) }; n }\n"
        out += "fn nest_a<r>(s: &[i64]) -> Buf<Buf<i64> in r> in r with Alloc in r { let n: Buf<Buf<i64> in r> in r = Buf::new(); for x in s { n.push(Buf::from_slice(&[*x])) }; n }\n"
        for k in ["Buf", "Row", "Of", "Nest"] + ["Bag"] * self.marked:
            h = typed(k, "heap")
            p = typed(k, "r")
            # One takes what its caller has of any region, and only what it is handed says which.
            out += f"fn on_{k}<r>(g: fn(&mut {p}, &mut {p}) -> Unit, s: &mut {p}, o: &mut {p}) {{ g(s, o) }}\n"
            out += f"fn by_{k}<G: Fn(&mut {h}, &mut {h}) -> Unit>(g: G, s: &mut {h}, o: &mut {h}) with G::E {{ g(s, o) }}\n"
        out += "".join(e.text() for e in self.exports)
        name, fn, call = wrong or ("", "", "")
        out += fn
        line = out.count("\n") if fn else None
        out += "fn main() -> u64 with Alloc in heap {\n    let h = 7u64;\n"
        out += "".join(f"    {d}\n" for d in self.decls["heap"] + self.before)
        out += "    let a = arena();\n    with a {\n" + "".join(f"        {d}\n" for d in self.decls["a"] + self.within)
        if wrong:
            out += f"        {call}\n"
            line = line or out.count("\n")
        xs = self.hash
        for n, (k, region, v) in self.held.items():
            # All there is at the end.
            at = KINDS[k][2].format(n)
            all = f"for x in {at}.as_slice() {{ h = all(h, x.as_slice()) }}" if k == "Nest" else f"h = all(h, {at}.as_slice())"
            out += f"        {all};\n"
            xs = folded(xs, [y for b in v for y in b] if k == "Nest" else v)
        # Arenas' values are used after: a loan that ended cannot be what refuses.
        return out + "    };\n    h\n}\n", line, xs


class Bad(Exception):
    pass


def run(cmd, cwd, **env):
    try:
        p = subprocess.run(cmd, cwd=cwd, env={**ENV, **env}, capture_output=True, text=True, errors="replace", timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return None, ""
    return p.returncode, p.stdout + p.stderr


def errors(said):
    return [(m[1], int(m[0])) for m in re.findall(r"^\S+?:(\d+):\d+: error\[([\w-]+)\]", said, re.M)]


def judged(p, weirs, dir, asan, count):
    def write(text):
        with open(os.path.join(dir, "p.weir"), "w") as f:
            f.write(text)

    text, _, want = p.text()
    write(text)
    for w, weir in enumerate(weirs):
        code, said = run([weir, "check", "--format", "short", "p.weir"], dir)
        if code != 0:
            raise Bad(f"weir {w} refuses a right program: {said[:600]}", text)
        code, said = run([weir, "run", "p.weir"], dir)
        if f"value {want}\n" not in said:
            raise Bad(f"weir {w} run: want {want}: {said[:600]}", text)
        code, said = run([weir, "build", "-O", "p.weir", "-o", "p"], dir, WEIR_BACKEND="")
        if code != 0:
            raise Bad(f"weir {w} build: {said[:600]}", text)
        code, said = run(["./p"], dir, LD_PRELOAD=asan, ASAN_OPTIONS="exitcode=66:detect_leaks=1", WEIR_RT="--report")
        if code != 0 or f"value {want}\n" not in said:
            raise Bad(f"weir {w} built: exit {code}, want {want}: {said[:900]}", text)
        count["right"] += 1
    for wrong in p.wrongs:
        text, line, _ = p.text(wrong)
        write(text)
        for w, weir in enumerate(weirs):
            code, said = run([weir, "check", "--format", "short", "p.weir"], dir)
            found = errors(said)
            if code == 0:
                raise Bad(f"weir {w} accepts {wrong[0]}: {wrong[1]}{wrong[2]}\n" + run([weir, "run", "p.weir"], dir)[1][:600], text)
            # What the call took by value is gone for the lines after it.
            if not any(rule in RULES and at == line for rule, at in found) or any(at != line and rule != "W-Move" for rule, at in found):
                raise Bad(f"weir {w} refuses {wrong[0]} elsewhere than at line {line}: {said[:600]}", text)
            count["refused"] += 1


def main():
    a = argparse.ArgumentParser(description="Fuzzes what Weir code may hand an export.")
    a.add_argument("--seed", type=int, default=0)
    a.add_argument("--count", type=int, default=20)
    a.add_argument("--minutes", type=float, default=60, help="no seed is begun after")
    a.add_argument("--weir", action="append", required=True)
    a.add_argument("--jobs", type=int, default=max(1, min(8, len(os.sched_getaffinity(0)))))
    a.add_argument("--unmarked", action="store_true", help='of a `weir` with no `export "C" struct`')
    a.add_argument("--keep", help="the directory for what fails")
    args = a.parse_args()
    args.weir = [os.path.abspath(w) if os.sep in w else shutil.which(w) or w for w in args.weir]
    asan = subprocess.run([CC, "-print-file-name=libclang_rt.asan-x86_64.so"], capture_output=True, text=True).stdout.strip()
    if not os.path.isfile(asan):
        asan = next(iter(glob.glob(os.path.join(subprocess.run([CC, "-print-resource-dir"], capture_output=True, text=True).stdout.strip(), "lib", "*", "libclang_rt.asan*.so"))), "")
    until = time.time() + 60 * args.minutes
    count = {"right": 0, "refused": 0}

    def job(seed):
        if time.time() > until:
            return seed, False, None
        with tempfile.TemporaryDirectory(prefix=f"callers-{seed}-") as dir:
            try:
                judged(Program(seed, not args.unmarked), args.weir, dir, asan, count)
            except Bad as b:
                if args.keep:
                    os.makedirs(args.keep, exist_ok=True)
                    with open(os.path.join(args.keep, f"{seed}.weir"), "w") as f:
                        f.write(b.args[1])
                return seed, True, b.args[0]
        return seed, True, None

    ran = bad = 0
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        for done in concurrent.futures.as_completed([pool.submit(job, s) for s in range(args.seed, args.seed + args.count)]):
            seed, was, said = done.result()
            ran += was
            if said:
                bad += 1
                print(f"seed {seed}: {said}", flush=True)
    print(f"{ran} seeds, {bad} failed; {count['right']} right programs run, {count['refused']} wrong calls refused")
    return 1 if bad or not (count["right"] and count["refused"]) else 0


if __name__ == "__main__":
    sys.exit(main())
