#!/usr/bin/env python3
"""The `noalias` monitor's route matrix (core.md §8.24; round r7820's hunt, docs/research/exclusive-monitor.md §4).

A callee whose parameter `a: &mut Int` native code marks `noalias` (`check::Index::param_alias`),
called with an `&mut` while a second copy of that `&mut` reaches the same activation by another
route, which the body (or code it runs) writes or reads beside `a`. Every aliased program is an
access R-Loan *Handing*, R-Spawn clause 15, W-Type clause 15 or R-Dyn refuses: the checker accepts
none, so the matrix holds the class under test (a rule that came to admit one would show it as a
HOLE: `noalias` fires on 620 of the 660 grid programs unchecked; the `war` rows of `gen`, which read
nothing through the route, are quiet). The copy `sep` is the accepted neighbour (decision 8283):
`b` a second `&mut` of other storage, so each route's program is one the checker takes where it
aliases nothing; its `dyn` rows are R-Dyn's (a `dyn` closure captures no `&mut`) and its `rc` rows
that write are W-Type clause 15's (an `&mut` in an `Rc` payload is shared-reached), the route's
own verdict under another rule's name.

Subject rules: R-Dyn R-Loan R-NoReentry R-ShapeStable R-SharedState R-Spawn W-Type

usage: routes.py --emit DIR (writes `DIR/noalias-<row>.w`). `just matrices noalias` checks every program
and runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt).

Grid row `<route>-<copy>-<body>`. Routes (how the second copy `b` reaches the callee):
  sval   a `copy` struct holding it, by value         sref   a `&C` holding it (read route)
  smut   a `&mut C` holding it                        arr    an `Array[1] &mut Int` by value
  opt    an `Option<&mut Int>` by value               clo    a closure capturing it
  dyn    a `dyn` closure capturing it, by `&`         state  handler state, through a capability
  clause a `tail` clause's parameter beside state     rc     an `Rc` payload holding it
  gen    a generic `T` instantiated at a struct       gmut   a generic `T` at `&mut Int` twice
  opres  lent inward to a callback the callee hands   mm     an `&mut &mut Int` to the first copy
         `gg.get(|q| …)`
  field  the first copy read out of a field the second route holds
  nest   the route handed on to an inner callee with `a`
Copies: `copy` (`let b = a`), `rb`/`rb2` (a reborrow, either way round), `id` (through `fn idm`),
`fld` (a struct field), `optc` (an `Option` match), `arrc` (an array element), `repl` (`replace`),
`opr` (the callback parameter `HG(a)` lends inward, the rest of `main` its body), `clo2` (a closure
returning it), `sep` (no copy: `b = &mut n2`, the control). `HG` lends its state only inward: a
borrow of it leaves no clause (R-HandOut clause 8).
Bodies: `wow` (write a, write route, read a),
`wr` (write route, read a), `rwr` (read a, write route, read a), `war` (write a, read route), `cw`
(route written by a callee handed it, then read a).

Hand rows `x-<name>`: a capability whose instance holds the copy (`cap-chain`, `cap-direct`), a
clause parameter beside state (`clause-state`), an `&` into `Ref`/`Rc` storage beside a writer
(`ref-handle`, `rc-closure`, `ref-state`), and a store over a struct the referent holds in place
(`store-inner`, decision 7975). A deferred same-thread child holding the copy (`child`) is
retired with deferral (decision 13272).

Referent rows `ref-<kind>-<body>` (decision 7973): what the marked parameter's referent is, the
route a closure writing it through a copy. Kinds: `struct` (a struct, its fields held in place),
`nested` (a struct in a struct), `refpay` (a `Ref` payload whole), `bytes` (a `Array[4] u8`), `span`
(a `slice_mut` view of bytes 1 to 3), `raw` (a `Buf` element, a raw slot, written by a callee),
`rawview` (a `Buf` view of slots 1 to 3, as bytes), `state` (a handler state field). Bodies `wow`,
`wr`, `rwr` as the grid's. Store rows `store-<holder>-<body>` (decision 7975): `a` is an `&mut`
of field `v` of a struct the holder holds in place (a local, handler state, a `Buf` element, a
`Ref` payload), and the closure stores a new struct over the holder whole, then writes its `v`:
the footprint must be the new struct's after the store. Bodies `wr` and `wow`.

Cell rows `cell-<form>-<at>-<route>-<w>` (design decision 87, R-SharedState clause 8): the marked
parameter's referent is a `mut` field of a `shared` handler `P`, which `bump()` writes (`same`)
or not (`none`) while `get(a, …)` reads `a` before and after the route runs. Forms: `n` `&self.n`;
`nm` `&mut self.n` for an `&mut Int` (`noalias`); `fld` `&self.s.a`; `whole` `&self.s`; `arr`
`array_ref(&self.v, 0usize)`; `box` `&self.b.k` of a `mut b: Box[heap] N`; `mat` a `match
&self.o` binder (`own` only: a payload borrow does not leave its clause). At: `dir` the op result
`p.peek()` handed in `main`; `w1` handed in `fn read[p: Pk]`; `own` the clause `run` hands its own
borrow. Routes: `bk` an arena `get` destroys, whose backing's `free` performs `p.bump()`; `clo` a
closure performing it. At `c068a9f1d` the `w1` and `own` rows of `n`, `fld`, `whole`, `arr`, `box`
under `bk` were accepted (R-Loan's mode rule) and `noalias` fires on the `same` ones; the checker
now refuses every cell row (`mat` is R-ShapeStable's at both, `nm` R-Loan's).
"""
import itertools, os, sys

PRE = """struct C: forget copy { r: &mut Int }
struct C2: forget { r: &mut Int }
struct M: forget { r: &mut Int, k: Int }
effect Y { tail op poke() -> Unit; tail op peek() -> Int; }
handler HY(mut q: &mut Int) for Y { tail poke() { *self.q = 2 } tail peek() { *self.q } }
effect Z { tail op set(x: &mut Int) -> Int; }
handler HZ(mut q: &mut Int) for Z { tail set(x: &mut Int) { *x = 1; *self.q = 2; *x } }
effect G { tail op get(f: fn(&mut Int) -> Int) -> Int; }
handler HG(mut q: &mut Int) for G { tail get(f: fn(&mut Int) -> Int) { f(&mut *self.q) } }
fn wr(x: &mut Int) -> Unit { *x = 2 }
fn rd(x: &Int) -> Int { *x }
fn idm(x: &mut Int) -> &mut Int { x }
"""

# Each route: (callee params after `a`, caps of the callee, call args after `a` (with `b`),
# write-through-route statement, read-through-route expression, setup in main, wrap of the call)
ROUTES = {
    "sval": ("c: C", "", "C { r: b }", "*c.r = 2", "*c.r", "", None),
    "sref": ("c: &C", "", "&cc", None, "*(*c).r", "let cc = C { r: b };", None),
    "smut": ("c: &mut C", "", "&mut cc", "*(*c).r = 2", "*(*c).r", "let cc = C { r: b };", None),
    "arr": ("xs: Array[1] &mut Int", "", "[b]", "let q = array_get(&xs, 0usize); *q = 2",
            "{ let q = array_get(&xs, 0usize); *q }", "", None),
    "opt": ("o: Option<&mut Int>", "", "Some<&mut Int>(b)",
            "match o { Some(x) => { *x = 2 }, None => {} }",
            "match o { Some(x) => *x, None => 0 }", "", None),
    "clo": ("f: fn() -> Unit", "", "|| -> Unit { *b = 2 }", "f()", None, "", None),
    "dyn": ("f: &Box[_] dyn fn() -> Unit", "", "&df", "f()", None,
            "let df = dyn[al] || -> Unit { *b = 2 };", "destroy df;"),
    "state": ("", "[y: Y]", "", "y.poke()", "y.peek()", "", "with y = HY(b) { CALL }"),
    "clause": None,
    "rc": ("h: &Rc[heap] C2", "", "&hh", "*(*h).r = 2", "*(*h).r", "let hh = rc[al](C2 { r: b });",
           "destroy hh;"),
    "gen": None,
    "gmut": None,
    "opres": ("", "[gg: G]", "", "gg.get(|q: &mut Int| -> Int { *q = 2; 0 })",
              "gg.get(|q: &mut Int| -> Int { *q })", "", "with gg = HG(b) { CALL }"),
    "mm": ("aa: &mut &mut Int", "", "&mut b", "**aa = 2", "**aa", "", None),
    "field": ("s: &mut M", "", "&mut ss", "*(*s).r = 2", "*(*s).r", "let ss = M { r: b, k: 0 };",
              None),
    "nest": ("c: &mut C", "", "&mut cc", "inner(a, c)", None, "let cc = C { r: b };", None),
}

BODIES = {
    "wow": "*a = 1; {W}; *a",
    "wr": "{W}; *a",
    "rwr": "let k = *a; {W}; k +% *a",
    "war": "*a = 1; {R}",
    "cw": "{CW}; *a",
}

COPIES = {
    "copy": "let a = &mut n; let b = a;",
    "rb": "let a = &mut n; let b = &mut *a;",
    "rb2": "let b = &mut n; let a = &mut *b;",
    "id": "let a = &mut n; let b = idm(a);",
    "fld": "let a = &mut n; let s0 = C { r: a }; let b = s0.r;",
    "optc": "let a = &mut n; let o0 = Some<&mut Int>(a); let b = match o0 { Some(x) => x, None => a };",
    "arrc": "let a = &mut n; let ar0 = [a]; let b = array_get(&ar0, 0usize);",
    "repl": "let k0 = 0; let a = &mut n; let s0 = C2 { r: &mut k0 }; let old = replace(&mut s0.r, a); let b = s0.r;",
    "opr": "let a = &mut n; with g0 = HG(a) { g0.get(|b: &mut Int| -> Int { {REST} }) }",
    "clo2": "let a = &mut n; let mk = |x: &mut Int| -> &mut Int { x }; let b = mk(a);",
    "sep": "let n2 = 0; let a = &mut n; let b = &mut n2;",
}

# The hunt's hand probes, each a *Handing* class the grid does not draw.
HAND = {
    "cap-chain": """effect P { tail op poke() -> Unit; }
handler HP(mut q: &mut Int) for P { tail poke() { *self.q = 2 } }
effect S { tail op go() -> Unit; }
handler HS[p: P] for S { tail go() { p.poke() } }
fn g[s: S](a: &mut Int) -> Int { *a = 1; s.go(); *a }
fn main() -> Int { let n = 0; let r = &mut n; with p = HP(r) { with s = HS[p] { g[s](r) } } }
""",
    "cap-direct": """effect P { tail op poke() -> Unit; }
handler HP(mut q: &mut Int) for P { tail poke() { *self.q = 2 } }
effect S { tail op set(x: &mut Int) -> Int; }
handler HS[p: P] for S { tail set(x: &mut Int) { *x = 1; p.poke(); *x } }
fn main() -> Int { let n = 0; let r = &mut n; with p = HP(r) { with s = HS[p] { s.set(r) } } }
""",
    "clause-state": """effect S { tail op set(x: &mut Int) -> Int; }
handler HS(mut q: &mut Int) for S { tail set(x: &mut Int) { *x = 1; *self.q = 2; *x } }
fn main() -> Int { let n = 0; let r = &mut n; let r2 = r; with s = HS(r2) { s.set(r) } }
""",
    "ref-handle": """struct P: forget { v: Int }
fn g<r: region>(a: &Int, h: Ref[r] P) -> Int { let k = *a; (*h).v = 2; k +% *a }
fn main[al: Alloc]() -> Int { let ar = arena[al](); let x = alloc_ref(ar, P { v: 1 }); let v = g(&(*x).v, x); destroy ar; v }
""",
    "rc-closure": """struct P: forget { v: Int }
fn g(a: &Int, f: fn() -> Unit) -> Int { let k = *a; f(); k +% *a }
fn main[al: Alloc, fr: Free]() -> Int { let x = rc[al](P { v: 1 }); let y = rc_clone(&x); let v = g(&(*x).v, || -> Unit { (*y).v = 2 }); destroy y; destroy x; v }
""",
    "ref-state": """struct P: forget { v: Int }
effect Y { tail op poke() -> Unit; }
handler HY<r: region>(h: Ref[r] P) for Y { tail poke() { (*self.h).v = 2 } }
fn g[y: Y](a: &Int) -> Int { let k = *a; y.poke(); k +% *a }
fn main[al: Alloc]() -> Int { let ar = arena[al](); let x = alloc_ref(ar, P { v: 1 }); let v = with y = HY(x) { g[y](&(*x).v) }; destroy ar; v }
""",
    "store-inner": """struct P: forget { v: Int, w: Int }
struct Q: forget { p: P, k: Int }
fn g(a: &mut Q, f: fn() -> Unit) -> Int { f(); (*a).p.v }
fn main() -> Int { let s = Q { p: P { v: 0, w: 0 }, k: 0 }; let a = &mut s; let b = a; g(a, || -> Unit { (*b).p = P { v: 2, w: 2 }; (*b).p.v = 3 }) }
""",
}


def mainfn(caps, copy, rest):
    """`main`: `let n = 0`, the copy form, then `rest` (inside the form when it wraps it)."""
    c = COPIES[copy]
    body = c.replace("{REST}", rest) if "{REST}" in c else f"{c} {rest}"
    return f"fn main{caps}() -> Int {{ let n = 0; {body} }}"


def program(route, copy, body):
    """The grid program of a row, or None where the route cannot spell the body."""
    if route == "clause":
        if body != "wow":
            return None
        return PRE + mainfn("", copy, "with z = HZ(b) { z.set(a) }") + "\n"
    if route == "gen":
        callee = "fn g<T: forget>(a: &mut Int, t: T, f: fn(T) -> Unit) -> Int { " \
            + BODIES[body].replace("{W}", "f(t)").replace("{R}", "{ destroy t; 0 }").replace("{CW}", "f(t)") + " }"
        call = "g<C>(a, C { r: b }, |c: C| -> Unit { *c.r = 2 })"
        return PRE + callee + "\n" + mainfn("", copy, call) + "\n"
    if route == "gmut":
        if body not in ("wr", "war"):
            return None
        callee = "fn g<T: forget>(a: T, b: T, w: fn(T) -> Unit, r: fn(T) -> Int) -> Int { " \
            + {"wr": "w(b); r(a)", "war": "w(a); r(b)"}[body] + " }"
        call = "g<&mut Int>(a, b, |x: &mut Int| -> Unit { *x = 2 }, |x: &mut Int| -> Int { *x })"
        return PRE + callee + "\n" + mainfn("", copy, call) + "\n"
    params, caps, args, w, r, setup, wrap = ROUTES[route]
    b = BODIES[body]
    if "{W}" in b and w is None or "{R}" in b and r is None:
        return None
    if route == "nest":
        cw = "inner(a, c)"
    else:
        cw = {"sval": "wrc(c)", "smut": "wr((*c).r)", "arr": "wr(array_get(&xs, 0usize))",
              "opt": "match o { Some(x) => wr(x), None => {} }", "clo": "f()", "dyn": "f()",
              "state": "pk[y]()", "rc": "wr((*h).r)",
              "opres": "gg.get(|q: &mut Int| -> Int { wr(q); 0 })", "mm": "wr(*aa)",
              "field": "wr((*s).r)", "sref": None}[route]
        if "{CW}" in b and cw is None:
            return None
    body_s = b.replace("{W}", w or "").replace("{R}", r or "").replace("{CW}", cw or "")
    ps = "a: &mut Int" + (", " + params if params else "")
    gcaps = caps
    extra = {"nest": "fn inner(x: &mut Int, c: &mut C) -> Unit { *(*c).r = 2; *x = 3 }\n",
             "sval": "fn wrc(c: C) -> Unit { *c.r = 2 }\n",
             "state": "fn pk[y: Y]() -> Unit { y.poke() }\n"}.get(route, "")
    callee = f"fn g{gcaps}({ps}) -> Int {{ {body_s} }}"
    capnames = [c for c, decl in (("y", "y: Y"), ("gg", "gg: G")) if decl in gcaps]
    cargs = f"[{', '.join(capnames)}]" if capnames else ""
    call = f"g{cargs}(a{', ' + args if args else ''})"
    if wrap and "CALL" in wrap:
        call = wrap.replace("CALL", call)
        tail = ""
    else:
        tail = wrap or ""
    main_caps = "[al: Alloc]" if "[al]" in setup else ""
    if tail:
        main = mainfn(main_caps, copy, f"{setup} let v = {call}; {tail} v")
    else:
        main = mainfn(main_caps, copy, f"{setup} {call}")
    return PRE + extra + callee + "\n" + main + "\n"


REF_PRE = """use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut_checked as buf_mut, Buf::slice_mut_checked as buf_slice_mut};
struct P: forget { v: Int, w: Int }
struct Q: forget { p: P, k: Int }
fn wr(x: &mut Int) -> Unit { *x = 2 }
fn wb[p: Panic](x: &mut Slice u8) -> Unit { byte_set[p](x, 0usize, 2u8) }
effect E { tail op run() -> Int; }
"""

BUF4 = "let v = buf_with_capacity<u8>[al](4usize); for i in 0..4 { buf_push<u8>[al](&mut v, 0u8) };"

# Each kind: (parameter type, capabilities of `g` and of `main`, setup in `main` binding `a`
# (or the argument expression in `arg`) and the route, write through `a`, read through `a`,
# write through the route, epilogue after the call)
REFERENTS = {
    "struct": ("&mut P", "", "", "let s = P { v: 0, w: 0 }; let a = &mut s; let b = a;", "a",
               "(*a).v = 1", "(*a).v", "(*b).v = 2", ""),
    "nested": ("&mut Q", "", "", "let s = Q { p: P { v: 0, w: 0 }, k: 0 }; let a = &mut s; let b = a;",
               "a", "(*a).p.v = 1", "(*a).p.v", "(*b).p.v = 2", ""),
    "refpay": ("&mut P", "", "[al: Alloc]", "let ar = arena[al](); let x = alloc_ref(ar, P { v: 0, w: 0 });",
               "&mut *x", "(*a).v = 1", "(*a).v", "(*x).v = 2", "destroy ar;"),
    "bytes": ("&mut Array[4] u8", "", "", "let k: Array[4] u8 = array_repeat(0u8, 4); let a = &mut k; let b = a;", "a",
              "byte_set(array_view_mut(a), 0usize, 1u8)", "from<u8, Int>(byte_at(array_view(&*a), 0usize))",
              "byte_set(array_view_mut(b), 0usize, 2u8)", ""),
    "span": ("&mut Slice u8", "[p: Panic]", "[p: Panic]",
             "let k: Array[4] u8 = array_repeat(0u8, 4); let b = &mut k; let a = slice_mut[p](array_view_mut(&mut k), 1usize, 3usize);",
             "a", "byte_set[p](a, 1usize, 1u8)", "from<u8, Int>(byte_at[p](&*a, 1usize))",
             "byte_set(array_view_mut(b), 2usize, 2u8)", ""),
    "raw": ("&mut Int", "", "[al: Alloc, p: Panic]",
            "let v = buf_with_capacity<Int>[al](1usize); buf_push<Int>[al](&mut v, 0); "
            "let a = buf_mut<Int>[p](&mut v, 0usize); let b = a;", "a", "*a = 1", "*a", "wr(b)",
            "destroy[al] v;"),
    "rawview": ("&mut Slice u8", "[p: Panic]", "[al: Alloc, p: Panic]",
                BUF4 + " let a = buf_slice_mut<u8>[p](&mut v, 1usize, 3usize); "
                "let b = buf_slice_mut<u8>[p](&mut v, 2usize, 3usize);", "a",
                "byte_set[p](a, 1usize, 1u8)",
                "from<u8, Int>(byte_at[p](&*a, 1usize))",
                "wb[p](b)", "destroy[al] v;"),
    "state": ("&mut Int", "", "", "let a = &mut self.k; let b = a;", "a", "*a = 1", "*a", "*b = 2", ""),
}


def call_body(body, pw, pr):
    """`g`'s body: `f()` is the route's write."""
    return {"wow": f"{pw}; f(); {pr}", "wr": f"f(); {pr}", "rwr": f"let k = {pr}; f(); k +% {pr}"}[body]


def referent_program(kind, body):
    ty, gcaps, mcaps, setup, arg, pw, pr, ow, tail = REFERENTS[kind]
    gargs = "[p]" if gcaps else ""
    callee = f"fn g{gcaps}(a: {ty}, f: fn() -> Unit) -> Int {{ {call_body(body, pw, pr)} }}"
    call = f"g{gargs}({arg}, || -> Unit {{ {ow} }})"
    if kind == "state":
        return (REF_PRE + callee + "\n"
                + f"handler H(mut k: Int) for E {{ tail run() {{ {setup} {call} }} }}\n"
                + "fn main() -> Int { with e = H(0) { e.run() } }\n")
    main = f"fn main{mcaps}() -> Int {{ {setup} let r = {call}; {tail} r }}"
    return REF_PRE + callee + "\n" + main + "\n"


# Each holder: (capabilities of `main`, setup binding `a` and `b`, the route's store over the
# holder whole, epilogue)
STORES = {
    "cell": ("", "let s = P { v: 0, w: 0 }; let a = &mut s.v; let b = &mut s;",
             "*b = P { v: 2, w: 2 }; (*b).v = 3", ""),
    "state": ("", "let a = &mut self.s.v; let b = &mut self.s;", "*b = P { v: 2, w: 2 }; (*b).v = 3", ""),
    "raw": ("[al: Alloc, p: Panic]",
            "let v = buf_with_capacity<P>[al](1usize); buf_push<P>[al](&mut v, P { v: 0, w: 0 }); "
            "let b = buf_mut<P>[p](&mut v, 0usize); let a = &mut (*b).v;",
            "wrp(b)", "destroy[al] v;"),
    "ref": ("[al: Alloc]",
            "let ar = arena[al](); let x = alloc_ref(ar, Q { p: P { v: 0, w: 0 }, k: 0 }); let a = &mut (*x).p.v;",
            "*x = Q { p: P { v: 2, w: 2 }, k: 2 }; (*x).p.v = 3", "destroy ar;"),
}


def store_program(holder, body):
    mcaps, setup, store, tail = STORES[holder]
    pre = REF_PRE + "fn wrp(x: &mut P) -> Unit { *x = P { v: 2, w: 2 }; (*x).v = 3 }\n"
    callee = f"fn g(a: &mut Int, f: fn() -> Unit) -> Int {{ {call_body(body, '*a = 1', '*a')} }}"
    call = f"g(a, || -> Unit {{ {store} }})"
    if holder == "state":
        return (pre + callee + "\n"
                + f"handler H(mut s: P) for E {{ tail run() {{ {setup} {call} }} }}\n"
                + "fn main() -> Int { with e = H(P { v: 0, w: 0 }) { e.run() } }\n")
    return pre + callee + "\n" + f"fn main{mcaps}() -> Int {{ {setup} let r = {call}; {tail} r }}\n"


# Each cell form: (prelude items, field declarations, the instance's name, its arguments, the
# borrow taken in a clause, the op's result type and `get`'s parameter type, the read through
# `a`, the write of the field, `finally`)
CELLS = {
    "n": ("", "mut n: Int", "P", "1", "&self.n", "&Int", "*a", "self.n = self.n +% 1", ""),
    "nm": ("", "mut n: Int", "P", "1", "&mut self.n", "&mut Int", "*a", "self.n = self.n +% 1", ""),
    "fld": ("struct S: forget copy { a: Int, b: Int }\n", "mut s: S", "P", "S { a: 1, b: 1 }",
            "&self.s.a", "&Int", "*a", "self.s.a = self.s.a +% 1", ""),
    "whole": ("struct S: forget copy { a: Int, b: Int }\n", "mut s: S", "P", "S { a: 1, b: 1 }",
              "&self.s", "&S", "(*a).a", "self.s.a = self.s.a +% 1", ""),
    "arr": ("", "mut v: Array[2] Int", "P", "[1, 1]", "array_ref(&self.v, 0usize)", "&Int", "*a",
            "self.v = [array_get(&self.v, 0usize) +% 1, 0]", ""),
    "mat": ("", "mut o: Option<Int>", "P", "Some<Int>(1)",
            "match &self.o { Some(q) => {USE}, None => 0 }", "&Int", "*a", "self.o = Some<Int>(2)", ""),
    "box": ("struct N: forget { k: Int }\n", "mut b: Box[heap] N", "P[fr]", "new[al] N { k: 1 }",
            "&self.b.k", "&Int", "*a", "self.b.k = self.b.k +% 1",
            " finally { let b = self.b; destroy[fr] b }"),
}

CELL_TR = """handler Tr[up: Alloc, p: Pk] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { p.bump(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
"""

# Each route: (the parameter of `get` after `a`, its write, the value handed, main's setup
# around the call (CALL))
CELL_ROUTES = {
    "bk": ("x: Arena", "destroy x", "y",
           "with t = Tr[al, p] { let y = arena[t](); with y { let b0 = rc[y.alloc](5); destroy b0 }; CALL }"),
    "clo": ("f: fn() -> Unit", "f()", "f", "let f = || -> Unit { p.bump() }; CALL"),
}


def cell_program(form, at, route, w):
    """A borrow of a `shared` instance's `mut` field handed as `a` beside a route into it."""
    pre, fdecl, inst, init, bor, ty, rd, write, fin = CELLS[form]
    rparam, rwrite, rval, setup = CELL_ROUTES[route]
    bump = write if w == "same" else "()"
    hcaps = "[fr: Free[heap]]" if inst != "P" else ""
    rname = rparam.split(":")[0]
    if at == "own":
        ops = f"tail op bump() -> Unit; tail op run({rparam}) -> Int;"
        use = bor.replace("{USE}", f"get(q, {rname})") if "{USE}" in bor else f"get({bor}, {rname})"
        clauses = f"tail bump() {{ {bump} }} tail run({rparam}) {{ {use} }}"
    elif "{USE}" in bor:
        return None  # a payload borrow does not leave the clause that took it (R-ShapeStable)
    else:
        ops = f"tail op peek() -> {ty}; tail op bump() -> Unit;"
        clauses = f"tail peek() {{ {bor} }} tail bump() {{ {bump} }}"
    body = f"let a0 = {rd}; {rwrite}; let b0 = {rd}; a0 *% 100 +% b0"
    text = pre + f"effect Pk {{ {ops} }}\n" \
        + f"handler P{hcaps}({fdecl}) for Pk shared {{ {clauses}{fin} }}\n" \
        + (CELL_TR if route == "bk" else "") \
        + f"fn get(a: {ty}, {rparam}) -> Int {{ {body} }}\n"
    if at == "own":
        call = f"p.run({rval})"
    elif at == "dir":
        call = f"get(p.peek(), {rval})"
    else:
        text += f"fn read[p: Pk]({rval}:{rparam.split(':', 1)[1]}) -> Int {{ get(p.peek(), {rval}) }}\n"
        call = f"read[p]({rval})"
    mcaps = ["al: Alloc"] if route == "bk" or hcaps else []
    mcaps += ["fr: Free"] if hcaps else []
    mc = f"[{', '.join(mcaps)}]" if mcaps else ""
    main = f"fn main{mc}() -> Int {{ let v = with p = {inst}({init}) {{ {setup.replace('CALL', call)} }}; v }}\n"
    return text + main


def programs():
    """`{row: text}`: the grid, the hand rows, then the referent, store and cell rows."""
    out = {}
    for route, copy, body in itertools.product(ROUTES, COPIES, BODIES):
        p = program(route, copy, body)
        if p is not None:
            out[f"{route}-{copy}-{body}"] = p
    for name, text in HAND.items():
        out[f"x-{name}"] = text
    for kind, body in itertools.product(REFERENTS, ("wow", "wr", "rwr")):
        out[f"ref-{kind}-{body}"] = referent_program(kind, body)
    for holder, body in itertools.product(STORES, ("wow", "wr")):
        out[f"store-{holder}-{body}"] = store_program(holder, body)
    for form, at, route, w in itertools.product(CELLS, ("dir", "w1", "own"), CELL_ROUTES, ("same", "none")):
        text = cell_program(form, at, route, w)
        if text is not None:
            out[f"cell-{form}-{at}-{route}-{w}"] = text
    return out


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for row, text in programs().items():
        with open(os.path.join(sys.argv[2], f"noalias-{row}.w"), "w") as f:
            f.write(text)


if __name__ == "__main__":
    main()
