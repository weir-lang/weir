#!/usr/bin/env python3
"""Route matrix of the shared-state class (round r7820, mutant 46744 of `just mutate-set`;
docs/research/shared-state-kernel.md; design decision 87, R-SharedState clause 8): a borrow of a
`shared` handler instance's `mut` state, handed as a borrow argument that native code marks
`noalias readonly` (`&T`) or `noalias` (`&mut T`), while the instance is entered and written
during the call by another route. A `shared` receiver's clauses write its `mut` fields in place
(R-SharedState), so such a borrow was not frozen, and R-Loan's mode rule (clause 4) judged it
compatible with the instance's shared entries. Since design decision 87 a `mut` field of a
`shared` handler is a cell no clause borrows.

Subject rules: R-HandOut R-Loan R-Migrate R-SharedState

usage: routes.py --emit DIR (writes DIR/shared-state-<row>.w); `just matrices shared-state` checks
every program and runs the monitors over the accepted ones (scripts/matrices.py,
tests/matrices/list.txt).

Program `<bor>-<wr>-<tgt>-<site>-<w>.w`:
  bor   the borrow handed: `op` an op result `&self.n`; `mut` an op result `&mut self.n` handed
        for an `&Int` parameter; `mutm` the same for an `&mut Int` parameter (`noalias`); `fld`
        `&self.s.a` of a `mut s: S`; `whole` `&self.s` whole, the callee reading `(*q).a`;
        `arr` `array_ref(&self.v, 0usize)` of a `mut v: Array[2] Int`; `frz` `&self.k` of a
        field not declared `mut` (frozen: the control).
  wr    the route into the instance during the call: `bk` an `Arena` argument whose backing's
        `free` performs on the instance (the callee destroys it); `bka` the same arena, fresh,
        the callee allocating through it (the backing's `alloc`); `bkc` a backing over a
        capability whose Δ_inst is the instance; `bks` the arena in a struct the callee takes
        apart; `capd` the callee names the instance's capability in its own list; `capc` the
        callee is given a capability whose instance's Δ_inst is it; `clo` a closure argument
        performing on it; `clofin` a closure argument installing an instance over it whose
        `finally` performs on it (a pending `Nursery` child performing on it, `child`, is
        retired with deferral, decision 13272).
  tgt   what the borrow is handed to: `fn` a function; `fn2` a function handing it on to the
        first; `clause` a `tail` clause of a handler `U`, the borrow an op argument.
  site  where the call is written: `dir` in `main`, where the instance, the backing, the
        closure and the child are in view; `w1` in `fn read`, which receives the capability, the
        arena, the closure and the other capabilities as parameters; `w2` in `fn read2` called by
        `read`.
  w     what the route's op `bump()` writes: `same` the borrowed field; `none` nothing.

Program `own-<bor>-<wr>-<tgt>-<site>-<w>.w`: a `shared` clause `run(x)` hands a borrow of its own
state (`bor` taken in the clause) with the owner its op was given, through the backing routes, to
`get` or `get2`, the op performed in `main` or in `read`. Program `fin-<bor>-<wr>-<w>.w`:
`finally[c]` hands one beside its own capability (`capd`, `clo`), an owner over a backing on `c`
(`bk`, and through `get2`, `bkw`), or keeps it in a local across `c.bump()` (`loc`). Program
`loc-<bor>-<w>.w`: the borrow kept in a local across `p.bump()` in `main`, no call.

1358 programs. Master `c068a9f1d`: 298 accepted, 184 a HOLE (`noalias`): every `same` row of a
`mut`-state borrow (`op`, `mut`, `fld`, `whole`, `arr`) under a backing route at `w1`/`w2`, and
of the `own` family; with the backing in view (`dir`) and on every other route, R-Loan. Design
decision 87 closes the 184 and accepts 84, quiet: the `frz` control and `finally`'s local rows.
"""
import itertools, os, sys

BORS = {
    # field decl, init, op decl result type, op body, param type, read of `q`, write of the field
    "op": ("mut n: Int", "1", "&Int", "&self.n", "&Int", "*q", "self.n = self.n +% 1"),
    "mut": ("mut n: Int", "1", "&mut Int", "&mut self.n", "&Int", "*q", "self.n = self.n +% 1"),
    "mutm": ("mut n: Int", "1", "&mut Int", "&mut self.n", "&mut Int", "*q", "self.n = self.n +% 1"),
    "fld": ("mut s: S", "S { a: 1, b: 1 }", "&Int", "&self.s.a", "&Int", "*q",
            "self.s.a = self.s.a +% 1"),
    "whole": ("mut s: S", "S { a: 1, b: 1 }", "&S", "&self.s", "&S", "(*q).a",
              "self.s.a = self.s.a +% 1"),
    "arr": ("mut v: Array[2] Int", "[1, 1]", "&Int", "array_ref(&self.v, 0usize)", "&Int", "*q",
            "self.v = [array_get(&self.v, 0usize) +% 1, 0]"),
    "frz": ("k: Int, mut n: Int", "1, 1", "&Int", "&self.k", "&Int", "*q", "self.n = self.n +% 1"),
}
WRS = ("bk", "bka", "bkc", "bks", "capd", "capc", "clo", "clofin")
TGTS = ("fn", "fn2", "clause")
SITES = ("dir", "w1", "w2")
WS = ("same", "none")

TR = """handler Tr[up: Alloc, p: Pk] for Alloc region up {
    tail alloc(l: Layout) { p.bump(); up.alloc(l) }
    tail free(m: Mem[_]) { p.bump(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}"""
HS = """effect Sk { tail op go() -> Unit; }
handler Hs[p: Pk] for Sk { tail go() { p.bump() } }"""
HF = """effect Fk { tail op nop() -> Unit; }
handler HF[p: Pk] for Fk { tail nop() { () } finally { p.bump() } }"""
TRC = HS + """
handler Tr[up: Alloc, s: Sk] for Alloc region up {
    tail alloc(l: Layout) { s.go(); up.alloc(l) }
    tail free(m: Mem[_]) { s.go(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}"""
BK = "let a = arena[t](); with a { let b0 = rc[a.alloc](5); destroy b0 };"

# Each route: (callee capability params, callee value params after `q`, the write in the body,
# the epilogue after the reads, the values passed (names), main's setup around the call (CALL),
# capabilities beyond `p` the wrappers and `U` pass, prelude items, main's capabilities)
ROUTES = {
    "bk": ([], ["x: Arena"], "destroy x", "", ["a"], f"with t = Tr[al, p] {{ {BK} CALL }}", TR),
    "bka": ([], ["x: Arena"], "with x { let b1 = rc[x.alloc](5); destroy b1 }", "destroy x;", ["a"],
            "with t = Tr[al, p] { let a = arena[t](); CALL }", TR),
    "bkc": ([], ["x: Arena"], "destroy x", "", ["a"],
            f"with s = Hs[p] {{ with t = Tr[al, s] {{ {BK} CALL }} }}", TRC),
    "bks": ([], ["o: Ow"], "match o { Ow(x, k) => { destroy x } }", "", ["o"],
            f"with t = Tr[al, p] {{ {BK} let o = Ow {{ x: a, k: 0 }}; CALL }}",
            "struct Ow: forget { x: Arena, k: Int }\n" + TR),
    "capd": (["p: Pk"], [], "p.bump()", "", [], "CALL", ""),
    "capc": (["s: Sk"], [], "s.go()", "", [], "with s = Hs[p] { CALL }", HS),
    "clo": ([], ["f: fn() -> Unit"], "f()", "", ["f"],
            "let f = || -> Unit { p.bump() }; CALL", ""),
    "clofin": ([], ["f: fn() -> Unit"], "f()", "", ["f"],
               "let f = || -> Unit { with h = HF[p] { h.nop() } }; CALL", HF),
}


def caps(cs):
    return f"[{', '.join(cs)}]" if cs else ""


def names(cs):
    return [c.split(":")[0].strip() for c in cs]


def head(bor, w):
    fdecl, init, rty, obody, _, _, write = BORS[bor]
    pre = ["struct S: forget copy { a: Int, b: Int }"] if bor in ("fld", "whole") else []
    bump = write if w == "same" else "()"
    pre.append(f"effect Pk {{ tail op peek() -> {rty}; tail op bump() -> Unit; }}")
    pre.append(f"handler P({fdecl}) for Pk shared {{ tail peek() {{ {obody} }} tail bump() {{ {bump} }} }}")
    return pre, init


def program(bor, wr, tgt, site, w):
    pre, init = head(bor, w)
    _, _, _, _, pty, rd, _ = BORS[bor]
    ccaps, cparams, write, epi, vals, setup, extra = ROUTES[wr]
    if extra:
        pre.append(extra)
    body = f"let a0 = {rd}; {write}; let b0 = {rd}; let r0 = a0 *% 100 +% b0; {epi} r0"
    params = ", ".join([f"q: {pty}"] + cparams)
    # The callee and how the call is spelled where `p` (and the route's names) are in scope;
    # an `&mut` result handed for an `&Int` parameter is reborrowed `&*` out of a local.
    vargs = ", ".join(["&*r" if bor == "mut" else "p.peek()"] + vals)
    let_r = "let r = p.peek(); " if bor == "mut" else ""
    if tgt in ("fn", "fn2"):
        pre.append(f"fn get{caps(ccaps)}({params}) -> Int {{ {body} }}")
        call_caps = caps(names(ccaps))
        if tgt == "fn2":
            fwd = ", ".join(["q"] + names(cparams))
            pre.append(f"fn get2{caps(ccaps)}({params}) -> Int {{ get{call_caps}({fwd}) }}")
            call = f"{let_r}get2{call_caps}({vargs})"
        else:
            call = f"{let_r}get{call_caps}({vargs})"
        ucaps = []
    else:
        pre.append(f"effect Uk {{ tail op use({params}) -> Int; }}")
        pre.append(f"handler U{caps(ccaps)} for Uk {{ tail use({params}) {{ {body} }} }}")
        call = f"{let_r}u.use({vargs})"
        ucaps = ["u: Uk"]
    # Wrappers receive `p`, the route's capabilities (`U`'s instance holds them under
    # `clause`), `u`, and the route's values.
    own = [c for c in ccaps if c != "p: Pk"] if tgt != "clause" else []
    wcaps = ["p: Pk"] + own + ucaps
    wparams = [{"a": "a: Arena", "f": "f: fn() -> Unit", "o": "o: Ow"}[v] for v in vals]
    wcall_caps = caps(names(wcaps))
    wargs = ", ".join(vals)
    wsig = f"{caps(wcaps)}({', '.join(wparams)}) -> Int"
    if site == "dir":
        inner = call
    elif site == "w1":
        pre.append(f"fn read{wsig} {{ {call} }}")
        inner = f"read{wcall_caps}({wargs})"
    else:
        pre.append(f"fn read2{wsig} {{ {call} }}")
        pre.append(f"fn read{wsig} {{ read2{wcall_caps}({wargs}) }}")
        inner = f"read{wcall_caps}({wargs})"
    if tgt == "clause":
        uinst = f"U{caps(names(ccaps))}"
        inner = f"with u = {uinst} {{ {inner} }}"
    full = setup.replace("CALL", inner)
    mcaps = "[al: Alloc]" if wr in ("bk", "bka", "bkc", "bks") else ""
    main = f"fn main{mcaps}() -> Int {{ let v = with p = P({init}) {{ {full} }}; v }}"
    return "\n".join(pre) + "\n" + main + "\n"


def local(bor, w):
    pre, init = head(bor, w)
    _, _, _, _, pty, rd, _ = BORS[bor]
    body = f"let q = p.peek(); let a0 = {rd}; p.bump(); let b0 = {rd}; a0 *% 100 +% b0"
    main = f"fn main() -> Int {{ let v = with p = P({init}) {{ {body} }}; v }}"
    return "\n".join(pre) + "\n" + main + "\n"


def own(bor, wr, tgt, site, w):
    """A `shared` clause hands a borrow of its own state with the owner its op was given."""
    pre, init = head(bor, w)
    _, _, _, obody, pty, rd, _ = BORS[bor]
    _, cparams, write, epi, vals, setup, extra = ROUTES[wr]
    pre.append(extra)
    xs = names(cparams)
    body = f"let a0 = {rd}; {write}; let b0 = {rd}; let r0 = a0 *% 100 +% b0; {epi} r0"
    params = ", ".join([f"q: {pty}"] + cparams)
    pre.append(f"fn get({params}) -> Int {{ {body} }}")
    callee = "get"
    if tgt == "fn2":
        pre.append(f"fn get2({params}) -> Int {{ get({', '.join(['q'] + xs)}) }}")
        callee = "get2"
    e = next(i for i, s in enumerate(pre) if s.startswith("effect Pk"))
    pre[e] = pre[e].replace("-> Unit; }", f"-> Unit; tail op run({', '.join(cparams)}) -> Int; }}")
    pre[e + 1] = pre[e + 1][:-2] + f" tail run({', '.join(cparams)}) {{ {callee}({', '.join([obody] + xs)}) }} }}"
    wparams = [{"a": "a: Arena", "o": "o: Ow"}[v] for v in vals]
    call = f"p.run({', '.join(vals)})"
    if site == "w1":
        pre.append(f"fn read[p: Pk]({', '.join(wparams)}) -> Int {{ {call} }}")
        call = f"read[p]({', '.join(vals)})"
    main = f"fn main[al: Alloc]() -> Int {{ let v = with p = P({init}) {{ {setup.replace('CALL', call)} }}; v }}"
    return "\n".join(pre) + "\n" + main + "\n"


def fin(bor, wr, w):
    """`finally[c]` hands a borrow of its own state beside a route into its own instance `c`."""
    pre, init = head(bor, w)
    _, _, _, obody, pty, rd, _ = BORS[bor]
    e = next(i for i, s in enumerate(pre) if s.startswith("effect Pk"))
    pre[e] = pre[e].replace("-> Unit; }", "-> Unit; tail op nop() -> Unit; }")
    body = f"let a0 = {rd}; {{W}}; let b0 = {rd}; a0 *% 100 +% b0"
    if wr == "capd":
        pre.append(f"fn get[c: Pk](q: {pty}) -> Int {{ {body.format(W='c.bump()')} }}")
        use = f"get[c]({obody})"
    elif wr == "clo":
        pre.append(f"fn get(q: {pty}, f: fn() -> Unit) -> Int {{ {body.format(W='f()')} }}")
        use = f"get({obody}, || -> Unit {{ c.bump() }})"
    elif wr in ("bk", "bkw"):
        pre.append(TR)
        pre.append(f"fn get(q: {pty}, x: Arena) -> Int {{ {body.format(W='destroy x')} }}")
        callee = "get"
        if wr == "bkw":
            pre.append(f"fn get2(q: {pty}, x: Arena) -> Int {{ get(q, x) }}")
            callee = "get2"
        use = f"with t = Tr[al, c] {{ {BK} {callee}({obody}, a) }}"
    else:
        use = f"{{ let q = {obody}; {body.format(W='c.bump()')} }}"
    caps = "[al: Alloc]" if wr in ("bk", "bkw") else ""
    h = pre[e + 1]
    pre[e + 1] = h[:-2] + " tail nop() { () } finally[c] { let v = " + use + "; () } }"
    pre[e + 1] = pre[e + 1].replace("handler P(", f"handler P{caps}(", 1)
    mcaps, inst = ("[al: Alloc]", "P[al]") if caps else ("", "P")
    main = f"fn main{mcaps}() -> Int {{ with p = {inst}({init}) {{ p.nop(); 0 }} }}"
    return "\n".join(pre) + "\n" + main + "\n"


def programs():
    out = {}
    for bor, wr, tgt, site, w in itertools.product(BORS, WRS, TGTS, SITES, WS):
        text = program(bor, wr, tgt, site, w)
        if text:
            out[f"{bor}-{wr}-{tgt}-{site}-{w}"] = text
    for bor, w in itertools.product(BORS, WS):
        out[f"loc-{bor}-{w}"] = local(bor, w)
    owns = ("op", "mutm", "fld", "whole", "arr", "frz")
    for bor, wr, tgt, site, w in itertools.product(owns, WRS[:4], ("fn", "fn2"), ("dir", "w1"), WS):
        out[f"own-{bor}-{wr}-{tgt}-{site}-{w}"] = own(bor, wr, tgt, site, w)
    for bor, wr, w in itertools.product(owns, ("capd", "clo", "bk", "bkw", "loc"), WS):
        out[f"fin-{bor}-{wr}-{w}"] = fin(bor, wr, w)
    return out


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit(__doc__)
    d = sys.argv[2]
    os.makedirs(d, exist_ok=True)
    for row, text in programs().items():
        with open(os.path.join(d, f"shared-state-{row}.w"), "w") as f:
            f.write(text)


if __name__ == "__main__":
    main()
