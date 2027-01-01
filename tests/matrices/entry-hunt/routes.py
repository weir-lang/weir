#!/usr/bin/env python3
"""The stream's hunt (docs/agent/rules.md rule 42; docs/research/entry-kernel.md §5).

Subject rules: R-Dyn R-Escape R-Loan R-Migrate R-Par R-Store W-ClosureBorrow W-Type

usage: routes.py --emit DIR (writes `DIR/entry-hunt-<row>.w`). `just matrices entry-hunt` checks every program
and runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt); the results history
lives in spikes/r7100-entry/hunt/.

One program per (unit kind, received shape, route to the write, borrow site); program name
`unit--shape--route--site`."""
import itertools, os, re, sys

S2 = "struct S2: forget { r: &mut Int }"
S = "struct S: forget { h: &mut S2 }"
SM = "struct SM: forget { r: &mut &mut Int }"
SR = "struct SR: forget { h: &Rc[heap] S2 }"
LL = "struct L: forget { v: &mut Int, next: Next }\nenum Next: forget { More(&mut L), End }"
HOLD = "struct Hold<T>: forget { v: T }"

# name: (decls, type, setup, arg, teardown, borrow(x) or None, write(x), read(x, y), pass(x),
#        needs Alloc)
SHAPES = {
    "mm": ([], "&mut &mut Int", "let n = 0; let m = &mut n;", "&mut m", "",
           "&*X", "**X = 5", "**Y", "&mut *X", False),
    "mmm": ([], "&mut &mut &mut Int", "let n = 0; let m = &mut n; let mm = &mut m;", "&mut mm", "",
            "&**X", "***X = 5", "**Y", "&mut *X", False),
    "m4": ([], "&mut &mut &mut &mut Int",
           "let n = 0; let m = &mut n; let mm = &mut m; let m3 = &mut mm;", "&mut m3", "",
           "&***X", "****X = 5", "**Y", "&mut *X", False),
    "mS": ([S2], "&mut S2", "let n = 0; let s2 = S2 { r: &mut n };", "&mut s2", "",
           "&(*X).r", "*(*X).r = 5", "**Y", "&mut *X", False),
    "mmS": ([S2], "&mut &mut S2", "let n = 0; let s2 = S2 { r: &mut n }; let m = &mut s2;",
            "&mut m", "", "&(**X).r", "*(**X).r = 5", "**Y", "&mut *X", False),
    "vS": ([S2, S], "S", "let n = 0; let s2 = S2 { r: &mut n };", "S { h: &mut s2 }", "",
           "&(*X.h).r", "*(*X.h).r = 5", "**Y", "S { h: &mut *X.h }", False),
    "vmm": ([SM], "SM", "let n = 0; let m = &mut n;", "SM { r: &mut m }", "",
            "&*X.r", "**X.r = 5", "**Y", "SM { r: &mut *X.r }", False),
    "Rc": ([S2], "&Rc[heap] S2", "let n = 0; let b = rc[al](S2 { r: &mut n });", "&b",
           "destroy b;", None, "*(*X).r = 5", "*(*X).r", "X", True),
    "mRc": ([S2], "&mut &Rc[heap] S2",
            "let n = 0; let b = rc[al](S2 { r: &mut n }); let rb = &b;", "&mut rb", "destroy b;",
            None, "*(**X).r = 5", "*(**X).r", "&mut *X", True),
    "sRc": ([S2], "& &Rc[heap] S2",
            "let n = 0; let b = rc[al](S2 { r: &mut n }); let rb = &b;", "&rb", "destroy b;",
            None, "*(**X).r = 5", "*(**X).r", "X", True),
    "vRc": ([S2, SR], "SR", "let n = 0; let b = rc[al](S2 { r: &mut n });", "SR { h: &b }",
            "destroy b;", None, "*(*X.h).r = 5", "*(*X.h).r", "SR { h: X.h }", True),
    "rec": ([LL], "&mut L",
            "let n = 0; let k = 1; let l0 = L { v: &mut k, next: End }; "
            "let l1 = L { v: &mut n, next: More(&mut l0) };", "&mut l1", "",
            "&(*X).v", "*(*X).v = 5", "**Y", "&mut *X", False),
}
# Widened by EntryCases (round r7100): a `Box` reached through one or two `&mut` (a `&Box` is
# frozen: W-Type), an `alloc_ref` cell (`Ref`) reached directly and through a by-value holder
# naming its region `home`. The last field is the capabilities `main` needs (`True` = `al: Alloc`).
HR = "struct HR: forget { h: &Ref[home] S2 }"
SHAPES.update({
    "mBox": ([S2], "&mut Box[heap] S2", "let n = 0; let bx = new[al] S2 { r: &mut n };",
             "&mut bx", "destroy[fr] bx;", "&(**X).r", "*(**X).r = 5", "**Y", "&mut *X",
             ("al: Alloc", "fr: Free")),
    "mmBox": ([S2], "&mut &mut Box[heap] S2",
              "let n = 0; let bx = new[al] S2 { r: &mut n }; let mb = &mut bx;", "&mut mb",
              "destroy[fr] bx;", "&(***X).r", "*(***X).r = 5", "**Y", "&mut *X",
              ("al: Alloc", "fr: Free")),
    "Ref": ([S2], "&Ref[_] S2",
            "let n = 0; let ar = arena[al](); let b = alloc_ref(ar, S2 { r: &mut n });", "&b", "",
            None, "*(*X).r = 5", "*(*X).r", "X", True),
    "vRef": ([S2, HR], "HR[_]",
             "let n = 0; let ar = arena[al](); let b = alloc_ref(ar, S2 { r: &mut n });",
             "HR { h: &b }", "", None, "*(*X.h).r = 5", "*(*X.h).r", "HR { h: X.h }", True),
})
# The capabilities each unit kind needs in `main` (beyond its shape's).
UNIT_CAPS = {"dyn": ("al: Alloc",),
             "par": ("th: Threads",), "terminal": ("pr: Process",), "lock": ("l: Lock",),
             "elem": ("al: Alloc", "fr: Free")}
BUF = ("use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, "
       "Buf::index_mut as buf_mut};")


def payload(sh):
    """For a shape received as `&mut T` from a local (`&mut s2`): (T, the local), else None.
    The `lock` and `elem` units move that local into a `Mutex` or a `Buf` and hand the unit
    the payload, as the `with_lock` callback and an element borrow receive it."""
    ty, arg = sh[1], sh[3]
    if ty.startswith("&mut ") and re.fullmatch(r"&mut [a-z0-9]+", arg):
        return ty[len("&mut "):], arg[len("&mut "):]
    return None


def wrapped(name, sh, wrapper):
    """A shape received inside a generic struct's by-value field."""
    decls, ty, setup, arg, td, b, w, r, p, al = sh
    if wrapper == "hold":
        inner = "X.v"
        return (decls + [HOLD], f"Hold<{ty}>", setup, f"Hold<{ty}> {{ v: {arg} }}", td,
                b and b.replace("X", inner), w.replace("X", inner), r.replace("X", inner),
                f"Hold<{ty}> {{ v: " + p.replace("X", inner) + " }", al)
    return sh


def body(sh, site, route, x):
    """The unit's body over received value `x`: a borrow (site `unit`) or none (`held`), the write
    by `route`, then the read."""
    _, ty, _, _, _, b, w, r, p, _ = sh
    sub = lambda s: s.replace("X", x)  # noqa: E731
    pre = f"let y = {sub(b)}; " if site == "unit" and b else ""
    rd = sub(r).replace("Y", "y") if pre else sub(r).replace("**Y", sub(w.split(" =")[0]))
    write = {
        "direct": sub(w) + ";",
        "callee1": f"w1({sub(p)});",
        "callee2": f"w2({sub(p)});",
        "callback": f"cbw(|z: {ty}| -> Unit {{ {w.replace('X', 'z')}; }}, {sub(p)});",
    }[route]
    return f"{pre}{write} {rd}"


def helpers(sh):
    _, ty, _, _, _, _, w, _, p, _ = sh
    return (f"fn w1(x: {ty}) -> Unit {{ {w.replace('X', 'x')}; }}\n"
            f"fn w2(x: {ty}) -> Unit {{ w1({p.replace('X', 'x')}) }}\n"
            f"fn cbw(g: fn({ty}) -> Unit, x: {ty}) -> Unit {{ g(x) }}\n")


def program(unit, sh, site, route):
    decls, ty, setup, arg, td, *_, al = sh
    caps = ("al: Alloc",) if al is True else (al or ())
    caps = list(dict.fromkeys(caps + UNIT_CAPS.get(unit, ())))
    m = f"[{', '.join(caps)}]" if caps else ""
    pre = (BUF + "\n" if unit == "elem" else "") + "\n".join(dict.fromkeys(decls)) + "\n" + helpers(sh)
    main = lambda call: f"fn main{m}() -> Int {{ {setup} let v = {call}; {td} v }}\n"  # noqa: E731
    bx = body(sh, site, route, "x")
    if unit == "fn":
        return pre + f"fn f(x: {ty}) -> Int {{ {bx} }}\n" + main(f"f({arg})")
    if unit == "closure-cb":
        return (pre + f"fn app(g: fn({ty}) -> Int, x: {ty}) -> Int {{ g(x) }}\n"
                + main(f"app(|x: {ty}| -> Int {{ {bx} }}, {arg})"))
    if unit == "closure-byname":
        return pre + main(f"{{ let g = |x: {ty}| -> Int {{ {bx} }}; g({arg}) }}")
    if unit == "dyn":
        return pre + main(f"{{ let d = dyn[al] |x: {ty}| -> Int {{ {bx} }}; let u = d({arg}); "
                          "destroy[al] d; u }")
    if unit in ("tail", "once", "linear", "fallible", "raise", "canon"):
        kind = "tail" if unit == "canon" else unit
        eff = "Poke<Self_>" if unit == "canon" else "Poke"
        hdr = "Poke<Int>" if unit == "canon" else "Poke"
        if kind in ("once", "linear"):
            cl = f"{kind} poke(x: {ty}) cont k {{ let q = {{ {bx} }}; resume k(q) }}"
        else:
            cl = f"{kind} poke(x: {ty}) {{ {bx} }}"
        canon = "canon Poke<Int> = HP;\n" if unit == "canon" else ""
        inst = "canon Poke<Int>" if unit == "canon" else "HP"
        return (pre + f"effect {eff} {{ {kind} op poke(x: {ty}) -> Int; }}\n"
                f"handler HP for {hdr} {{ {cl} }}\n{canon}"
                + main(f"with c = {inst} {{ c.poke({arg}) }}"))
    if unit == "within":
        _, _, _, _, _, b, w, r, p, _ = sh
        pre_b = f"let y = {b.replace('X', 'x')}; " if site == "unit" and b else ""
        rd = (r.replace("X", "x").replace("Y", "y") if pre_b
              else r.replace("X", "x").replace("**Y", w.split(" =")[0].replace("X", "x")))
        inner = {"direct": w.replace("X", "x"), "callee1": f"w1({p.replace('X', 'x')})",
                 "callee2": f"w2({p.replace('X', 'x')})",
                 "callback": f"cbw(|z: {ty}| -> Unit {{ {w.replace('X', 'z')}; }}, {p.replace('X', 'x')})"}[route]
        return (pre + "limit soft = names only {} ground {};\n"
                f"fn f(x: {ty}) -> Int {{ {pre_b}within soft {{ {inner} }}; {rd} }}\n"
                + main(f"f({arg})"))
    if unit == "capture":
        return pre + f"fn f(x: {ty}) -> Int {{ let g = || -> Int {{ {bx} }}; g() }}\n" + main(f"f({arg})")
    if unit in ("glue", "finally", "clause-self"):
        bs = body(sh, site, route, "self.h")
        if unit == "glue":
            return (pre + f"struct G: destruct {{ h: {ty.replace('[_]', '[home]')} }} drop {{ let z = {{ {bs} }}; }}\n"
                    + main(f"{{ let s = G {{ h: {arg} }}; destroy s; 0 }}"))
        cl = ("tail poke() { 0 } finally { let z = { " + bs + " }; let hh = self.h; }"
              if unit == "finally" else "tail poke() { " + bs + " }")
        return (pre + "effect Poke { tail op poke() -> Int; }\n"
                f"handler HP(mut h: {ty}) for Poke {{ {cl} }}\n"
                + main(f"with c = HP({arg}) {{ c.poke() }}"))
    if unit == "par":
        # `par` is written in a `cross` handler's clause (R-Par); a one-branch `par` there.
        return (pre + f"effect Poke {{ tail op poke(x: {ty}) -> Int; }}\n"
                f"handler HP[th: Threads] for Poke shared cross {{ tail poke(x: {ty}) {{ "
                f"par[th] i in 0..1 {{ let z = {{ {bx} }}; }}; 0 }} }}\n"
                + main(f"with c = HP[th] {{ c.poke({arg}) }}"))
    if unit == "terminal":
        return (pre + f"effect Poke {{ terminal op poke(x: {ty}) -> !; }}\n"
                f"handler HP[pr: Process] for Poke {{ terminal poke(x: {ty}) {{ let z = {{ {bx} }}; pr.abort() }} }}\n"
                + main(f"with c = HP[pr] {{ c.poke({arg}) }}"))
    if unit == "fieldloop":
        # The loop walks a struct every row declares (`S2` is not in every shape's decls).
        return (pre + "struct F1: forget { a: Int }\n"
                f"fn f(x: {ty}) -> Int {{ comptime for g in fields<F1>() {{ let z = {{ {bx} }}; }}; 0 }}\n"
                + main(f"f({arg})"))
    if unit in ("lock", "elem"):
        t, local = payload(sh)
        # The local moved into the `Mutex` or `Buf`: its teardown (`destroy[fr] bx`) becomes the
        # container's, the `Buf`'s own `destroy[fr] bv` covering its element.
        moved = re.search(rf"\b{local}\b", td) is not None
        if moved:
            main = lambda call: f"fn main{m}() -> Int {{ {setup} let v = {call}; v }}\n"  # noqa: E731
        if unit == "lock":
            mtd = td.replace(local, "mx") if moved else ""
            return (pre + f"fn f[l: Lock](q: &Mutex[{t}]) -> Int {{ l.with_lock(q, |x: &mut {t}| -> Int {{ {bx} }}) }}\n"
                    + main(f"{{ let mx = mutex({local}); let u = f[l](&mx); {mtd} u }}"))
        return (pre + f"fn f(q: &mut Buf<{t}>) -> Int {{ if 0usize < q.len {{ let x = buf_mut<{t}>(q, 0usize); {bx} }} else {{ 0 }} }}\n"
                + main(f"{{ let bv = buf_with_capacity<{t}>[al](1usize); buf_push<{t}>[al](&mut bv, {local}); "
                       f"let u = f(&mut bv); destroy[fr] bv; u }}"))
    raise ValueError(unit)


# The `Spawn` stack's two same-thread child units (`child`, a `spawn_local` child; `task`, a
# `Nursery` child under `LocalExecutor`) are retired with same-thread children (decision 13272).
UNITS = ["fn", "closure-cb", "closure-byname", "dyn", "tail", "once", "linear", "fallible",
         "raise", "canon", "within", "capture", "glue", "finally", "clause-self",
         "par", "terminal", "fieldloop", "lock", "elem"]
ROUTES = ["direct", "callee1", "callee2", "callback"]
SITES = ["unit", "held"]


def programs():
    shapes = dict(SHAPES)
    for n in ["mm", "mS", "vS", "Rc", "vRc"]:
        shapes[f"hold-{n}"] = wrapped(n, SHAPES[n], "hold")
    progs = {}
    for unit, (sn, sh), route, site in itertools.product(UNITS, shapes.items(), ROUTES, SITES):
        if site == "unit" and sh[5] is None:
            continue
        if unit in ("lock", "elem") and payload(sh) is None:
            continue
        name = f"{unit}--{sn}--{route}--{site}"
        progs[name + ".w"] = program(unit, sh, site, route)
    return progs


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"entry-hunt-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
