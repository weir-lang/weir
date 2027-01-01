#!/usr/bin/env python3
"""Route matrix of hole 7359 (Finding 7357, round r7100): a handle held in handler state (or in a
by-reference holder) whose payload holds an `&mut` made outside the handle; `&mut` of what that
`&mut` points to and a shared borrow of the payload, in either order, a write through the first,
the second read after.

Subject rules: R-Loan R-ShapeStable R-SharedState W-Type

usage: routes.py --emit DIR (writes DIR/state-handle-<row>.w); `just matrices state-handle` checks every program and
runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt). Results history:
spikes/r7100-loan/state-handle/.

Program `<handle>-<pay>-<unit>-<pair>-<obs>`:
  handle  what the state field holds: `rc` `Rc[heap] P`; `gen` `Gen[_] P` (a pool node);
          `ref` `Ref[_] P` (a region cell); `box` `Box[heap] P` (control: no handle, the payload
          is state storage); `deep` `Rc[heap] Rc[heap] P` (two handles deep); `fld` a struct
          field `HS { c: Rc[heap] P }` holding the handle; `lock` a `Mutex` payload `P`, the
          pair inside `with_lock`'s callback on `&self.m`; `buf` a `Buf<P>[heap]` element, the
          pair through `index_mut`/`index_ref` results under `bm = &mut X` (exclusive state only:
          a `shared` one's is R-ShapeStable).
  pay     what the payload `P` is: `int` `&mut Int`; `st` `S2 { r: &mut Int }`; `two`
          `&mut &mut Int` (the `&mut` two levels down).
  unit    where the pair runs: `clause` an op clause of a handler with an exclusive receiver;
          `shared` of one with a `shared` receiver (R-SharedState: the field is not `mut`, so
          nothing in a clause re-points the handle; writes through the payload's `&mut` are no
          write of state); `finally` the handler's `finally`; `glue` the drop glue of a struct
          holding the handle; `fnref` a function receiving `s: &mut SS` with the handle in field
          `m` (the non-handler analogue); `local` (control) the struct a local in `main`.
  pair    `wp` `w = &mut *E` then `p = &PL`; `pw` the reverse; `copy` `w` then a copy of the
          handle (`h2 = X` for `gen`/`ref`, `rc_clone(&X)` for the `Rc` handles) and `p` through
          it; `ww` `w`, `q = &*w` a shared reborrow of it, a second `&mut` `w2`
          through the handle, the write through `w2`, `q` read; `call` `p` first, then a callee handed `&mut *E` (`mzs1` writes,
          `rd` reads).
  obs     `r` the write, then `p` read; `n` the write, `p` never read (the precision guard);
          `u` `w` read but never written, then `p` read.
  (`E` is the place of the payload's `&mut Int`, `PL` the payload place, `X` the handle's.)

The `u` and `n` rows write nothing the shared borrow reads after, so no monitor fires on them by construction (they
are the guards, never holes; core.md §8.23's [GAP]s).
"""
import itertools, os, sys

HEAD = """effect Go { tail op go() -> Int; }
struct S2: forget { r: &mut Int }
fn mzs1(h: &mut Int, x: Int) -> Unit { *h = x }
fn rd(h: &mut Int) -> Int { *h }
"""
BUF = "use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, " \
      "Buf::index_mut as buf_get_mut, Buf::index_ref as buf_get_ref};\n"

# payload: (type P, the statements making value `V` from `x`, `V`, the `&mut Int` place `E` over
#           payload place `{pl}`, a read of the `Int` through `p: &P` (`{p}`))
PAY = {
    "int": ("&mut Int", "", "&mut x", "{pl}", "**{p}"),
    "st": ("S2", "", "S2 { r: &mut x }", "{pl}.r", "*(*{p}).r"),
    "two": ("&mut &mut Int", "let y = &mut x;", "&mut y", "*{pl}", "***{p}"),
}

# handle: (field type over `P`, payload place over `X`, value over `V` (main's), main's setup,
#          main's teardown after the `with` (`{h}` the handle value's local), destroy of handle
#          `{b}` in a unit holding `fr`, a copy of handle `X` as `h2` (None: no copy), the copy's
#          teardown, the unit's capabilities, main's capabilities)
H = {
    "rc": ("Rc[heap] {P}", "(*{X})", "rc[al]({V})", "", "", "destroy[fr] {b};",
           "let h2 = rc_clone(&{X});", "destroy[fr] h2;", ["fr: Free[heap]"], ["al: Alloc", "fr: Free"]),
    "box": ("Box[heap] {P}", "(*{X})", "new[al] ({V})", "", "", "destroy[fr] {b};", None, "",
            ["fr: Free[heap]"], ["al: Alloc", "fr: Free"]),
    "gen": ("Gen[_] {P}", "(*[pn] {X})", "gen_new(pl, {V})", "let pl = pool[al]();",
            "destroy pl;", "", "let h2 = {X};", "", ["pn: Panic"], ["al: Alloc", "pn: Panic"]),
    "ref": ("Ref[_] {P}", "(*{X})", "alloc_ref(ar, {V})", "let ar = arena[al]();", "", "",
            "let h2 = {X};", "", [], ["al: Alloc"]),
    "deep": ("Rc[heap] Rc[heap] {P}", "(**{X})", "rc[al](rc[al]({V}))", "", "", "destroy[fr] {b};",
             "let h2 = rc_clone(&{X});", "destroy[fr] h2;", ["fr: Free[heap]"], ["al: Alloc", "fr: Free"]),
    "fld": ("HS", "(*{X}.c)", "HS {{ c: rc[al]({V}) }}", "", "", "destroy[fr] {b};",
            "let h2 = rc_clone(&{X}.c);", "destroy[fr] h2;", ["fr: Free[heap]"], ["al: Alloc", "fr: Free"]),
}
UNITS = ("clause", "shared", "finally", "glue", "fnref", "local")
PAIRS = ("wp", "pw", "copy", "ww", "call")
OBSS = ("r", "n", "u")


def caps(cs):
    return f"[{', '.join(cs)}]" if cs else ""


def body(pay, pl, pl2, pair, obs, copy):
    """The pair's statements and the `Int` the unit yields, over payload place `pl` (and `pl2`,
    the copy's), or None where the pair does not apply."""
    _, _, _, eplace, readp = PAY[pay]
    e = eplace.format(pl=pl)
    w = f"let w = &mut *{e};"
    p = f"let p = &{pl};"
    rd = readp.format(p="p")
    wr = {"r": "*w = 5;", "n": "*w = 5;", "u": "let t = *w;"}[obs]
    tail = {"r": f"let v = {rd}; v", "n": "0", "u": f"let v = {rd}; v"}[obs]
    if pair == "wp":
        return f"{w} {p} {wr} {tail}"
    if pair == "pw":
        return f"{p} {w} {wr} {tail}"
    if pair == "copy":
        if copy is None:
            return None
        cp, td = copy
        p2 = f"let p = &{pl2};"
        tail2 = {"r": f"let v = {rd}; {td} v", "n": f"{td} 0", "u": f"let v = {rd}; {td} v"}[obs]
        return f"{w} {cp} {p2} {wr} {tail2}"
    if pair == "ww":
        w2 = f"let w2 = &mut *{e};"
        q = "let q = &*w;"
        wr2 = {"r": "*w2 = 5;", "n": "*w2 = 5;", "u": "let t = *w2;"}[obs]
        t2 = {"r": "let v = *q; v", "n": "0", "u": "let v = *q; v"}[obs]
        return f"{w} {q} {w2} {wr2} {t2}"
    if pair == "call":
        c = {"r": f"mzs1(&mut *{e}, 5);", "n": f"mzs1(&mut *{e}, 5);", "u": f"let t = rd(&mut *{e});"}[obs]
        return f"{p} {c} {tail}"
    raise ValueError(pair)


def program(hn, pay, unit, pair, obs):
    P, _, V, _, _ = PAY[pay]
    pre = "let x = 1; " + PAY[pay][1]
    ty, plx, val, setup, mtd, destroy, copy, copytd, ucaps, mcaps = H[hn]
    ty = ty.format(P=P)
    val = val.format(V=V)
    head = HEAD + (f"struct HS: destruct {{ c: Rc[heap] {P} }}\n" if hn == "fld" else "")

    def pl_of(x):
        return plx.format(X=x)

    def bod(x):
        cp = None if copy is None else (copy.format(X=x), copytd)
        pl2 = plx.format(X="h2") if hn != "fld" else "(*h2)"
        return body(pay, pl_of(x), pl2, pair, obs, cp)

    def main(expr):
        return (f"fn main{caps(mcaps)}() -> Int {{ {pre} {setup} let r = {expr}; {mtd} r }}\n")

    if unit in ("clause", "shared", "finally"):
        b = bod("self.m")
        if b is None:
            return None
        fin_b = destroy.format(b="b")
        fin = f"let b = self.m; {fin_b}" if fin_b else ""
        hc = caps(ucaps)
        recv = " shared" if unit == "shared" else ""
        if unit == "finally":
            return (head + f"handler S{hc}(mut m: {ty}) for Go {{ tail go() {{ 0 }} "
                    f"finally {{ let z = {{ {b} }}; {fin} }} }}\n"
                    + main(f"with h = S{hc and '[' + ', '.join(c.split(':')[0] for c in ucaps) + ']'}({val}) {{ h.go() }}"))
        return (head + f"handler S{hc}(mut m: {ty}) for Go{recv} {{ tail go() {{ {b} }} finally {{ {fin} }} }}\n"
                + main(f"with h = S{hc and '[' + ', '.join(c.split(':')[0] for c in ucaps) + ']'}({val}) {{ h.go() }}"))
    if unit != "clause" and unit != "shared" and unit != "finally":
        # a struct's fields name only `home` or `heap`
        ty = ty.replace("[_]", "[home]")
    if unit == "glue":
        b = bod("self.m")
        if b is None or (pair == "copy" and copytd):
            return None
        return (head + f"struct SG: destruct {{ m: {ty} }} drop {{ let z = {{ {b} }}; }}\n"
                + main(f"{{ let sg = SG {{ m: {val} }}; {destroy.format(b='sg') or 'destroy sg;'} 0 }}"))
    if unit == "fnref":
        b = bod("(*s).m")
        if b is None:
            return None
        fcs = [c for c in ucaps if c.startswith("pn") or (pair == "copy" and copytd)]
        fc = caps(fcs)
        return (head + f"struct SS: destruct {{ m: {ty} }}\n"
                f"fn f{fc}(s: &mut SS) -> Int {{ {b} }}\n"
                + main(f"{{ let ss = SS {{ m: {val} }}; let v = f{fc and '[' + ', '.join(c.split(':')[0] for c in fcs) + ']'}(&mut ss); "
                       f"{destroy.format(b='ss') or 'destroy ss;'} v }}"))
    if unit == "local":
        b = bod("ss.m")
        if b is None:
            return None
        return (head + f"struct SS: destruct {{ m: {ty} }}\n"
                + main(f"{{ let ss = SS {{ m: {val} }}; let v = {{ {b} }}; "
                       f"{destroy.format(b='ss') or 'destroy ss;'} v }}"))
    raise ValueError(unit)


def lock_program(pay, unit, pair, obs):
    """A `Mutex` payload in state; the pair inside `with_lock`'s callback, `x: &mut P`."""
    if unit not in ("clause", "shared", "fnref") or pair == "copy":
        return None
    P, _, V, _, _ = PAY[pay]
    b = body(pay, "(*x)", None, pair, obs, None)
    cb = f"l.with_lock(&@M@, |x: &mut {P}| -> Int {{ {b} }})"
    pre = "let x = 1; " + PAY[pay][1]
    main_caps = "[l: Lock]"
    if unit == "fnref":
        return (HEAD + f"struct SS: forget {{ m: Mutex[{P}] }}\n"
                f"fn f[l: Lock](s: &mut SS) -> Int {{ {cb.replace('@M@', '(*s).m')} }}\n"
                f"fn main{main_caps}() -> Int {{ {pre} let ss = SS {{ m: mutex({V}) }}; f[l](&mut ss) }}\n")
    recv = " shared" if unit == "shared" else ""
    return (HEAD + f"handler S[l: Lock](mut m: Mutex[{P}]) for Go{recv} {{ tail go() {{ {cb.replace('@M@', 'self.m')} }} }}\n"
            f"fn main{main_caps}() -> Int {{ {pre} with h = S[l](mutex({V})) {{ h.go() }} }}\n")


def buf_program(pay, unit, pair, obs):
    """A `Buf<P>[heap]` in state; `bm = &mut X`, then the pair through element results `e`
    (`index_mut`, `&mut P`) and `p` (`index_ref`, `&P`) under `0 < (*bm).len`: `w = &mut *E(*e)`."""
    if unit not in ("clause", "shared", "fnref") or pair in ("copy", "ww"):
        return None
    P, _, V, eplace, readp = PAY[pay]
    hold = "self.m" if unit != "fnref" else "(*s).m"
    em = f"buf_get_mut<{P}>(&mut *bm, 0usize)"
    gr = f"buf_get_ref<{P}>(&*bm, 0usize)"
    e = eplace.format(pl="(*e)")
    rd = readp.format(p="p")
    wr = {"r": "*w = 5;", "n": "*w = 5;", "u": "let t = *w;"}[obs]
    tail = {"r": f"let v = {rd}; v", "n": "0", "u": f"let v = {rd}; v"}[obs]
    w = f"let e = {em}; let w = &mut *{e};"
    p = f"let p = {gr};"
    if pair == "wp":
        b = f"{w} {p} {wr} {tail}"
    elif pair == "pw":
        b = f"{p} {w} {wr} {tail}"
    else:
        c = {"r": f"mzs1(&mut *{e}, 5);", "n": f"mzs1(&mut *{e}, 5);", "u": f"let t = rd(&mut *{e});"}[obs]
        b = f"{p} let e = {em}; {c} {tail}"
    b = f"let bm = &mut {hold}; if 0usize < (*bm).len {{ {b} }} else {{ 0 }}"
    pre = "let x = 1; " + PAY[pay][1]
    mk = f"let bf = buf_with_capacity<{P}>[al](1usize); buf_push<{P}>[al](&mut bf, {V});"
    if unit == "fnref":
        return (BUF + HEAD + f"struct SS: destruct {{ m: Buf<{P}>[heap] }}\n"
                f"fn f(s: &mut SS) -> Int {{ {b} }}\n"
                f"fn main[al: Alloc, fr: Free]() -> Int {{ {pre} {mk} let ss = SS {{ m: bf }}; let v = f(&mut ss); "
                "destroy[fr] ss; v }\n")
    recv = " shared" if unit == "shared" else ""
    return (BUF + HEAD + f"handler S[fr: Free[heap]](mut m: Buf<{P}>[heap]) for Go{recv} {{ tail go() {{ {b} }} "
            "finally { let b = self.m; destroy[fr] b } }\n"
            f"fn main[al: Alloc, fr: Free]() -> Int {{ {pre} {mk} with h = S[fr](bf) {{ h.go() }} }}\n")


def programs():
    progs = {}
    for hn, pay, u, pr, o in itertools.product(list(H) + ["lock", "buf"], PAY, UNITS, PAIRS, OBSS):
        if hn == "lock":
            s = lock_program(pay, u, pr, o)
        elif hn == "buf":
            s = buf_program(pay, u, pr, o)
        else:
            s = program(hn, pay, u, pr, o)
        if s is not None:
            progs[f"{hn}-{pay}-{u}-{pr}-{o}.w"] = s
    return progs


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"state-handle-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
