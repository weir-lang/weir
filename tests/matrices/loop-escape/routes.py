#!/usr/bin/env python3
"""Route matrix of decision 7319 (`VIEWS` in tests/native.rs refused on r7100-loans-entry): an
`&mut` taken outside a scope, held outside it; inside the scope something ends it (T1, T3, a
write) or does not (a direct read); after the scope the holder is not used, read, reborrowed, or
re-pointed and read.

Subject rules: R-Escape R-Loan W-ClosureBorrow W-Type

usage: routes.py --emit DIR (writes DIR/loop-escape-<row>.w); `just matrices loop-escape` checks every program and
runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt). Results history:
spikes/r7100-loan/loop-escape/.

Program `<where>-<holder>-<ender>-<after>`:
  where   the scope the ender runs in: `for` a counted `for` body; `forblock` a block nested in a
          `for` body; `while` a `loop` whose `if` breaks after two passes; `loopbrk` a `loop`
          body that `break`s (no back edge); `block` a block; `closure` a closure body called by
          name; `match` a `match` arm; `with` a `with` body; `if` an `if` branch.
  holder  what holds the `&mut` outside: `local` `a = &mut n`; `field` a struct field
          `SM { m: &mut n }`; `view` a slice view `buf_slice_mut_checked(&mut n, 0, 1)` of a
          `Buf` (an element range's loan, which no site names: the VIEWS shape); `rc` an `Rc`
          payload `rc(SM { m: &mut n })`; `capture` a closure `|| (*a).x` capturing `a = &mut n`.
  ender   what runs inside: `shb` T1, a shared borrow `&n`; `shbcall` T1, `&n` a call operand
          (`for v in &ys` elaborates to `index_ref_checked(&ys, i)`); `part` T1, a shared borrow of
          a part (`&n.x`, a view's `&n.len`); `read` a direct read `n.x` (ends nothing); `use`
          T3, a value use `let c = a0; a0 = c;` of `a0`, the `&mut` the holder's borrow is
          taken through (`&mut *a0`); `write` a write `n.x = 5` (a view's `buf_push(&mut n, 2)`,
          a call writing by its footprint); `mutb` an `&mut n` (R-Loan clause 15).
  after   the holder after the scope: `none` never used; `read` read through; `reb` reborrowed
          (`&mut *a`) and read through; `repoint` given a fresh borrow of `n`, then read; `first`
          not used after, but read inside the scope before the ender: the next iteration of a
          loop with a back edge reads it after the ender ended it.

Expected: R-Loan where the ender ends the loan and `after` is `read` or `reb`, or `first` in a
loop with a back edge (`for`, `forblock`, `while`); acceptance otherwise. Every ender but `read`
ends it, but a view's `part`: `&n.len` is a place apart from the
elements the view's own loan lends (R-Loan clause 14: an element range a call lends is a loan of
its own). A re-pointed `field` is R-Loan whatever the ender: a store adds to the holder's origins
(R-Store clause 1), so the field keeps its old loan, which the re-point's own `&mut n` ends. A
`closure` whose body reads the holder (`first`) and writes `n` (`write`, `mutb`) is R-Loan: a
closure called by name ends at the call the loans its body writes (decision 719), its own
capture of the holder's among them (Rust's E0499 likewise).
"""
import itertools, os, sys

HEAD = """use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut_checked as buf_slice_mut_checked, Buf::index_ref_checked as buf_get_ref_checked};
struct P: forget { x: Int, y: Int }
struct SM: forget { m: &mut P }
effect E0 { tail op e0() -> Unit; }
handler H0 for E0 { tail e0() { () } }
fn rdp(p: &P) -> Int { (*p).x }
"""

WHERES = ("for", "forblock", "while", "loopbrk", "block", "closure", "match", "with", "if")
HOLDERS = ("local", "field", "view", "rc", "capture")
ENDERS = ("shb", "shbcall", "part", "read", "use", "write", "mutb")
AFTERS = ("none", "read", "reb", "repoint", "first")


def holder(h, ender):
    """(setup, the borrow the holder takes, read-after, reborrow-after, re-point-after,
    teardown, capabilities) for holder `h`; the borrow is taken through `a0` for `use`."""
    view = h == "view"
    init = ("let n = buf_with_capacity<Int>[al](2usize); buf_push<Int>[al](&mut n, 1);" if view
            else "let n = P { x: 1, y: 2 };")
    src = "&mut *a0" if ender == "use" else "&mut n"
    pre = init + (" let a0 = &mut n;" if ender == "use" else "")
    if view:
        take = f"buf_slice_mut_checked<Int>[pn]({src}, 0usize, 1usize)"
        return (f"{pre} let a = {take};", "let z = a.len;", "let r2 = &mut *a; let z = r2.len;",
                "a = buf_slice_mut_checked<Int>[pn](&mut n, 0usize, 1usize); let z = a.len;",
                "destroy[fr] n;", ["al: Alloc", "fr: Free", "pn: Panic"])
    if h == "local":
        return (f"{pre} let a = {src};", "let z = (*a).x;", "let r2 = &mut *a; let z = (*r2).x;",
                "a = &mut n; let z = (*a).x;", "", [])
    if h == "field":
        return (f"{pre} let st = SM {{ m: {src} }};", "let z = (*st.m).x;",
                "let r2 = &mut *st.m; let z = (*r2).x;", "st.m = &mut n; let z = (*st.m).x;", "",
                [])
    if h == "rc":
        return (f"{pre} let hc = rc[al](SM {{ m: {src} }});", "let z = (*(*hc).m).x;",
                "let r2 = &mut *(*hc).m; let z = (*r2).x;", None, "destroy hc;", ["al: Alloc"])
    if h == "capture":
        return (f"{pre} let a = {src}; let k = || -> Int {{ (*a).x }};", "let z = k();", None,
                None, "", [])
    raise ValueError(h)


def ender_stmt(e, view):
    return {
        "shb": "let s = &n;",
        "shbcall": ("let s = buf_get_ref_checked<Int>[pn](&n, 0usize);" if view
                    else "let t = rdp(&n);"),
        "part": "let s = &n.len;" if view else "let s = &n.x;",
        "read": "let t = n.len;" if view else "let t = n.x;",
        "use": "let c = a0; a0 = c;",
        "write": "buf_push<Int>[al](&mut n, 2);" if view else "n.x = 5;",
        "mutb": "let m2 = &mut n;",
    }[e]


def scope(w, st):
    if w == "for":
        return f"for i in 0usize..2usize {{ {st} () }};"
    if w == "forblock":
        return f"for i in 0usize..2usize {{ {{ {st} () }} }};"
    if w == "while":
        return (f"let j = 0u32; loop {{ if j < 2u32 {{ {st} j = add_proved(j, 1u32) }} "
                f"else {{ break }} }};")
    if w == "loopbrk":
        return f"loop {{ {st} break }};"
    if w == "block":
        return f"{{ {st} () }};"
    if w == "closure":
        return f"let c1 = || -> Unit {{ {st} () }}; c1();"
    if w == "match":
        return f"match Some<Int>(1) {{ Some(z0) => {{ {st} () }}, None => () }};"
    if w == "with":
        return f"with h0 = H0 {{ {st} () }};"
    if w == "if":
        return f"let c0 = 1; if c0 < 2 {{ {st} () }} else {{ () }};"
    raise ValueError(w)


def program(w, h, e, a):
    setup, rd, reb, rep, td, cs = holder(h, e)
    after = {"none": "", "read": rd, "reb": reb, "repoint": rep, "first": ""}[a]
    if after is None:
        return None
    st = ender_stmt(e, h == "view")
    if a == "first":
        st = f"{rd} {st}"
    caps = [c for c in ("al: Alloc", "fr: Free", "pn: Panic") if c in cs]
    cl = f"[{', '.join(caps)}]" if caps else ""
    return (HEAD + f"fn main{cl}() -> Int {{\n    {setup}\n    {scope(w, st)}\n    {after}\n"
            f"    {td}\n    0\n}}\n")


def programs():
    progs = {}
    for w, h, e, a in itertools.product(WHERES, HOLDERS, ENDERS, AFTERS):
        s = program(w, h, e, a)
        if s is not None:
            progs[f"{w}-{h}-{e}-{a}.w"] = s
    return progs


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"loop-escape-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
