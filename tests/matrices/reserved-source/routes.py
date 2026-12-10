#!/usr/bin/env python3
"""Route matrix of decision 8080 (R-Loan clause 16, two-phase operands): an evaluated, unconsumed
operand holding an `&mut` read out of a place is reserved while a later operand runs; the later
operand changes that place (re-points, writes through, moves it), with a shared borrow of the
old referent `b` live, and the site then writes `b` through the reserved operand. Before the fix
the site activated the reservation through what its source place held at the site (`c` once
re-pointed), not through the loan the operand took, so the borrow survived and its read after the
site saw the write (`violation[frozen-referent]`). docs/research/reserve-kernel.md.

Subject rules: R-Loan R-Store W-ClosureBorrow

usage: routes.py --emit DIR (writes DIR/reserved-source-<row>.w); `just matrices reserved-source`
checks every program and runs the monitors over the accepted ones (scripts/matrices.py,
tests/matrices/list.txt).

Program `<event>-<site>-<form>-<bw>-<read>.w`, `main` holding `b = 1`, `c = 2`, `d = 3`:
  event  what the later operand does to the source place `M` (the place holding the `&mut` the
         operand was read from; for `loc`, `b` itself), after taking the borrow: `rep`
         `M = &mut c`; `wr` `*M = 7`; `mut` `let mm = &mut M; *mm = &mut c`; `rpl`
         `replace(&mut M, &mut c)`; `clo` a closure re-pointing `M`, called by name; `mov` the
         root holder moved or copied out (`let t = s`); `none` nothing (the control).
  site   where the operand is pending: `call` `f(OP, LATER)`; `call2` the operand second,
         `f2(0, OP, LATER)`; `op` a perform `e.set(OP, LATER)` whose clause writes through it;
         `bi` the built-in `replace(OP, LATER)`; `ctor` a handler constructor `HM(OP, LATER)`
         whose clause writes through its field, entered by `h.go()`; `lit` a struct literal
         `WS { m: OP, n: LATER }` written through after (no reservation: the control site).
  form   the operand: `m` the copy `m` of `let m = &mut b`; `rb` `&mut *m`; `par` the copy of a
         function's `&mut` parameter `m` (its referent a stand-in no loan lends, R-Loan clause
         11); `loc` `&mut b` of the local itself; `fld` the field `s.m` of a local struct; `h1`..`h3` the field `m` reached
         through a chain of 1 to 3 `&mut` holders (`(*h1).m`, `(**h2).m`, `(***h3).m`); `cst` a
         `copy` struct `s` holding the `&mut`, handed by value; `st` the field `self.m` of an
         exclusive handler's state, in its clause (`M` re-pointed at the field `self.m2`, since
         a clause local is no outer storage, R-Store clause 6).
  bw     the shared borrow of `b` (through `M`): `pre` taken before the site, `let w = &*M`;
         `op` taken in the later operand and stored to an outer local `w`; `st` stored into an
         outer struct's field `sw.r`; `cal` stored there by a callee, `put(&mut sw, &*M)`;
         `none` no borrow (the control, `rd` only). Handler state holds no borrow a clause
         stores (R-Store clause 2), so it enters as the source instead (form `st`).
  read   `rd` the borrow read after the site; `nord` read before the event only (quiet by
         construction: its last use precedes the site's write).
Rows that do not apply are not written: `bi` with `cst` (no `&mut` operand), `loc` with `mov`
and `wr` (a write of `b` is `rep`'s `b = 7`), `none` borrow with `nord`.
"""
import itertools, os, sys

EVENTS = ("rep", "wr", "mut", "rpl", "clo", "mov", "none")
SITES = ("call", "call2", "op", "bi", "ctor", "lit")
FORMS = ("m", "rb", "par", "loc", "fld", "h1", "h2", "h3", "cst", "st")
BWS = ("pre", "op", "st", "cal", "none")
READS = ("rd", "nord")


def program(event, site, form, bw, read):
    cst = form == "cst"
    PT = "C" if cst else "&mut Int"  # the operand's type
    W = "*m.m" if cst else "*m"  # the write a callee makes through it
    decls = [
        "struct S: forget { m: &mut Int }",
        "struct C: forget copy { m: &mut Int }",
        "struct WR: forget { r: &Int }",
        f"fn f(m: {PT}, n: Int) -> Int {{ {W} = 5; n }}",
        f"fn f2(n0: Int, m: {PT}, n: Int) -> Int {{ {W} = 5; n }}",
        f"struct WS: forget {{ m: {PT}, n: Int }}",
        f"effect E {{ tail op set(m: {PT}, n: Int) -> Int; }}",
        f"handler HE for E {{ tail set(m: {PT}, n: Int) {{ {W} = 5; n }} }}",
        "effect G { tail op go() -> Int; }",
        f"handler HM(mut m: {PT}, mut n: Int) for G {{ tail go() {{ "
        f"{'*self.m.m' if cst else '*self.m'} = 5; self.n }} }}",
        "fn put(s: &mut WR, x: &Int) -> Unit { (*s).r = x }",
        "effect Q { tail op run() -> Int; }",
    ]
    # The setup, the source place `M`, the operand `OP`.
    if form == "par":
        setup, M, OP, root = "", "m", "m", "m"
    elif form in ("m", "rb"):
        setup, M, OP = "let m = &mut b;", "m", ("m" if form == "m" else "&mut *m")
        root = "m"
    elif form == "loc":
        setup, M, OP, root = "", "b", "&mut b", "b"
    elif form == "fld":
        setup, M, OP, root = "let s = S { m: &mut b };", "s.m", "s.m", "s"
    elif form == "st":
        setup, M, OP, root = "", "self.m", "self.m", "self.m"
    elif form == "cst":
        setup, M, OP, root = "let s = C { m: &mut b };", "s.m", "s", "s"
    else:
        k = int(form[1])
        chain = ["let s = S { m: &mut b };", "let h1 = &mut s;"]
        for i in range(2, k + 1):
            chain.append(f"let h{i} = &mut h{i - 1};")
        setup = " ".join(chain)
        M = f"({'*' * k}h{k}).m"
        OP, root = M, f"h{k}"
    # The shared borrow of `b` through `M` (of `b` itself for `loc`).
    B = "&b" if form == "loc" else f"&*{M}"
    alt = "self.m2" if form == "st" else "&mut c"
    # The event on `M`.
    if form == "loc":
        ev = {
            "rep": "b = 7;",
            "mut": "let mm = &mut b; *mm = 7;",
            "rpl": "let o = replace(&mut b, 7);",
            "clo": "let k = || -> Unit { b = 7 }; k();",
            "none": "",
        }[event]
    else:
        ev = {
            "rep": f"{M} = {alt};",
            "wr": f"*{M} = 7;",
            "mut": f"let mm = &mut {M}; *mm = {alt};",
            "rpl": f"let o = replace(&mut {M}, {alt});",
            "clo": f"let k = || -> Unit {{ {M} = {alt} }}; k();",
            "mov": f"let t = {root};",
            "none": "",
        }[event]
    # The borrow: where it is taken and how it is read.
    outer, pre, take, rd = "", "", "", ""
    if bw == "pre":
        pre, rd = f"let w = {B};", "*w"
    elif bw == "op":
        outer, take, rd = "let w = &d;", f"w = {B};", "*w"
    elif bw == "st":
        outer, take, rd = "let sw = WR { r: &d };", f"sw.r = {B};", "*sw.r"
    elif bw == "cal":
        outer, take, rd = "let sw = WR { r: &d };", f"put(&mut sw, {B});", "*sw.r"
    # `nord`: the borrow is read before the event, never after the site.
    early = f"let x0 = {rd};" if read == "nord" else "let x0 = 0;"
    later = f"{{ {take} {early} {ev} x0 }}"
    if site == "call":
        call = f"f({OP}, {later})"
    elif site == "call2":
        call = f"f2(0, {OP}, {later})"
    elif site == "op":
        call = f"with e = HE() {{ e.set({OP}, {later}) }}"
    elif site == "bi":
        call = f"replace({OP}, {later})"
    elif site == "ctor":
        call = f"with h = HM({OP}, {later}) {{ h.go() }}"
    else:
        wr = "*t.m.m = 5;" if cst else "*t.m = 5;"
        call = f"{{ let t = WS {{ m: {OP}, n: {later} }}; {wr} t.n }}"
    tail = f"r +% {rd}" if read == "rd" and bw != "none" else "r"
    body = f"{setup} {outer} {pre} let r = {call}; {tail}"
    if form == "par":
        decls.append(f"fn g(m: &mut Int) -> Int {{ let c = 2; let d = 3; {body} }}")
        main = "fn main() -> Int { let b = 1; g(&mut b) }"
    elif form == "st":
        decls.append(f"handler HQ(mut m: &mut Int, mut m2: &mut Int) for Q {{ tail run() {{ "
                     f"let d = 3; {body} }} }}")
        main = "fn main() -> Int { let b = 1; let c = 2; with q = HQ(&mut b, &mut c) { q.run() } }"
    else:
        main = f"fn main() -> Int {{ let b = 1; let c = 2; let d = 3; {body} }}"
    return "\n".join(decls) + "\n" + main + "\n"


def rows():
    for row in itertools.product(EVENTS, SITES, FORMS, BWS, READS):
        event, site, form, bw, read = row
        if site == "bi" and form == "cst":
            continue
        if form == "loc" and event in ("mov", "wr"):
            continue
        if bw == "none" and read == "nord":
            continue
        yield row


def programs():
    return {f"{'-'.join(row)}.w": program(*row) for row in rows()}


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"reserved-source-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
