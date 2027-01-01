#!/usr/bin/env python3
"""The identity matrix of round r7100's EntryFix (docs/agent/rules.md rule 42).

Subject rules: R-BoundSupply R-Dyn R-Envelope R-Escape R-HandOut R-Loan R-Residual R-Spawn W-ClosureBorrow W-Type

usage: routes.py --emit DIR (writes `DIR/entry-identity-<row>.w`). `just matrices entry-identity` checks every
program and runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt); the results
history lives in spikes/r7100-entry/identity/.

A unit that stores and writes nothing cannot be the reason it is refused. One program per
(unit kind, received shape, body), where the body does nothing, reads through every position,
returns (or reads through) a copy of an inner shared borrow, or passes the value on to a callee
of the same signature with an empty body. Program name `unit--shape--body`."""
import itertools, os, re, sys

S2 = "struct S2: forget { r: &mut Int }"
VS = "struct VS: forget { r: &Int }"
VM = "struct VM: forget { r: &mut Int }"
ES = "enum ES: forget { A(&Int), B }"
EM = "enum EM: forget { A(&mut Int), B }"
LL = "struct L: forget { v: &mut Int, next: Next }\nenum Next: forget { More(&mut L), End }"
BUF = ("use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, "
       "Buf::index_checked as buf_get_checked};")
HA = "struct HA: forget { p: &mut Option<Arena> }"
CAPS = {"al": "al: Alloc", "pn": "pn: Panic", "l": "l: Lock", "f": "f: Free[heap]", "fr": "fr: Free"}


def shape(decls, ty, setup, arg, td="", reads=(), copy=None, pass_=None, caps=(), ucaps=(),
          consume="", ccaps=(), region=None, sreads=None):
    """`reads`: Int expressions over `X`; `sreads`: the same where `X` is a state field (a call
    `self.h(1)` names a capability `self`, W-Name); `copy`: (expression over `X` holding an inner
    shared borrow, its type, an Int read of it over `C`); `pass_`: `X` handed on at type `ty`;
    `caps`: what main needs; `ucaps`: what a body reading through it needs; `consume`: the
    statement a by-value owner of a linear value ends with, and `ccaps` what it needs (every
    body's, and the pass-on callee's); `region`: the local region main makes it in, which `[R]`
    in its types names (`_` in a function's signature, a region parameter in a handler's)."""
    return dict(decls=list(decls), ty=ty, setup=setup, arg=arg, td=td, reads=list(reads),
                copy=copy, pass_=pass_, caps=set(caps), ucaps=list(ucaps), consume=consume,
                ccaps=list(ccaps), region=region, sreads=sreads)


SHAPES = {}

# `&`/`&mut` chains over `Int`, one to four deep, every order.
for k in range(1, 5):
    for c in itertools.product("sm", repeat=k):
        name = "".join(c)
        b = lambda m: "&" if m == "s" else "&mut "  # noqa: E731
        ty = "".join(b(m) if m == "m" else "& " for m in c) + "Int"
        ty = ty.replace("& &", "& &").replace("&mut &", "&mut &")
        setup, prev = "let n0 = 0;", "n0"
        for i, m in enumerate(reversed(c)):
            if i == k - 1:
                arg = f"{b(m)}{prev}"
            else:
                setup += f" let n{i + 1} = {b(m)}{prev};"
                prev = f"n{i + 1}"
        copy = None
        for j in range(1, k):
            if c[j] == "s":
                cty = "".join(b(m) if m == "m" else "& " for m in c[j:]) + "Int"
                copy = ("*" * j + "X", cty.strip(), "*" * (k - j) + "C")
                break
        pass_ = "X" if c[0] == "s" else "&mut *X"
        SHAPES[name] = shape([], ty.strip(), setup, arg, reads=["*" * k + "X"], copy=copy,
                             pass_=pass_)

# By-value holders, boxes, arrays and buffers holding `&`/`&mut`.
SHAPES["struct-s"] = shape([VS], "VS", "let n = 1;", "VS { r: &n }", reads=["*X.r"],
                           copy=("X.r", "&Int", "*C"), pass_="VS { r: X.r }")
SHAPES["struct-m"] = shape([VM], "VM", "let n = 1;", "VM { r: &mut n }", reads=["*X.r"],
                           pass_="VM { r: &mut *X.r }")
SHAPES["enum-s"] = shape([ES], "ES", "let n = 1;", "A(&n)",
                         reads=["match X { A(r) => *r, B => 0 }"], pass_="X")
SHAPES["enum-m"] = shape([EM], "EM", "let n = 1;", "A(&mut n)",
                         reads=["match X { A(r) => *r, B => 0 }"], pass_="X")
SHAPES["box-s"] = shape([], "&Box[heap] &Int", "let n = 1; let bx = new[al] (&n);", "&bx",
                        "destroy bx;", reads=["***X"], copy=("**X", "&Int", "*C"), pass_="X",
                        caps=["al"])
SHAPES["box-m"] = shape([], "&mut Box[heap] &mut Int", "let n = 1; let bx = new[al] (&mut n);",
                        "&mut bx", "destroy bx;", reads=["***X"], pass_="&mut *X", caps=["al"])
SHAPES["arr-s"] = shape([], "Array[2] &Int", "let n = 1;", "[&n, &n]",
                        reads=["{ let e = array_get(&X, 0usize); *e }",
                               "{ let e = array_get(&X, 1usize); *e }"],
                        copy=("array_get(&X, 0usize)", "&Int", "*C"), pass_="X")
SHAPES["arr-m"] = shape([], "Array[1] &mut Int", "let n = 1;", "[&mut n]",
                        reads=["{ let e = array_ref(&X, 0usize); **e }"], pass_="X")
SHAPES["buf-s"] = shape([BUF], "&Buf<&Int>",
                        "let n = 1; let bv = buf_with_capacity<&Int>[al](1usize); "
                        "buf_push<&Int>[al](&mut bv, &n);", "&bv", "destroy[f] bv;",
                        reads=["{ let e = buf_get_checked<&Int>[pn](X, 0usize); *e }"],
                        copy=("buf_get_checked<&Int>[pn](X, 0usize)", "&Int", "*C"), pass_="X",
                        caps=["al", "f"], ucaps=["pn"])
SHAPES["buf-m"] = shape([BUF], "&mut Buf<&mut Int>",
                        "let n = 1; let bv = buf_with_capacity<&mut Int>[al](1usize); "
                        "buf_push<&mut Int>[al](&mut bv, &mut n);", "&mut bv", "destroy[f] bv;",
                        pass_="&mut *X", caps=["al", "f"])
SHAPES["rec"] = shape([LL], "&mut L",
                      "let n = 0; let k = 1; let l0 = L { v: &mut k, next: End }; "
                      "let l1 = L { v: &mut n, next: More(&mut l0) };", "&mut l1",
                      reads=["*(*X).v"], pass_="&mut *X")

# Parts that borrow without being borrows (decision 7279's positions, decision 7280's owner two
# borrows down or behind a borrow field): an arena, a `Slots` table, a `fn` value and a `dyn`
# box, by value, behind `&`/`&mut`, two borrows down and in a holder. A do-nothing body receiving
# one runs nothing it carries.
SHAPES["own-v"] = shape([], "Arena", "let a = arena[al]();", "a", pass_="X", caps=["al"])
SHAPES["own-s"] = shape([], "&Arena", "let a = arena[al]();", "&a", pass_="X", caps=["al"])
# Behind `&mut` the arena keeps its brand (`&mut Arena[a]`): a clause's, a closure's or a
# field's `&mut Arena` is another type (W-Type, `tail--own-m--nothing`), so it is a region shape.
SHAPES["own-m"] = shape([], "&mut Arena[R]", "let a = arena[al]();", "&mut a", pass_="&mut *X",
                        caps=["al"], region="a")
SHAPES["own-mm"] = shape([], "&mut &mut Option<Arena>",
                         "let o = Some<Arena>(arena[al]()); let ro = &mut o;", "&mut ro",
                         pass_="&mut *X", caps=["al"])
SHAPES["own-opt"] = shape([], "&mut Option<Arena>", "let o = Some<Arena>(arena[al]());",
                          "&mut o", pass_="&mut *X", caps=["al"])
SHAPES["own-field"] = shape([HA], "HA", "let o = Some<Arena>(arena[al]());", "HA { p: &mut o }",
                            pass_="HA { p: &mut *X.p }", caps=["al"])
# A `Slots` table is made only as a handler constructor argument and dropped only in `finally`
# (`slot_drop(self.s)`): its rows are `finally`'s alone (programs()).
SHAPES["slots-v"] = shape([], "Slots[Unit, once]", "", "slots[al]()", consume="slot_drop(X);",
                          caps=["al"])
SHAPES["fn-v"] = shape([], "fn(Int) -> Int", "let n = 1;", "|z: Int| -> Int { z +% n }",
                       reads=["X(1)"], pass_="X")
DYNT = "Box[heap] dyn fn(Int) -> Int"
DYNM = "let k = 1; let d = dyn[al] |z: Int| -> Int { z +% k };"
SHAPES["dyn-v"] = shape([], DYNT, DYNM, "d", reads=["X(1)"], pass_="X", consume="destroy[f] X;",
                        ccaps=["f"], caps=["al"], sreads=["{ let fh = &X; fh(1) }"])
SHAPES["dyn-s"] = shape([], f"&{DYNT}", DYNM, "&d", "destroy d;", reads=["X(1)"], pass_="X",
                        caps=["al"], sreads=["{ let fh = &*X; fh(1) }"])
SHAPES["dyn-m"] = shape([], f"&mut {DYNT}", DYNM, "&mut d", "destroy d;", reads=["X(1)"],
                        pass_="&mut *X", caps=["al"], sreads=["{ let fh = &*X; fh(1) }"])

# Handles holding a struct with an `&mut`, reached by value, `&`, `&mut`, `&mut &`, `& &mut`,
# `& &` and `&mut &mut`.
HANDLES = {
    # name: (handle type, `[R]` its region, make, teardown of `b` when main keeps it, caps, read
    #        of handle place P, ucaps, consume of a by-value handle P, by-value teardown, the
    #        region main makes it in)
    "Rc": ("Rc[heap] S2", "let b = rc[al](S2 { r: &mut n });", "destroy b;", ["al"],
           "*P.r", [], "destroy P;", "", None),
    "Ref": ("Ref[R] S2", "let a = arena[al](); let b = alloc_ref(a, S2 { r: &mut n });", "",
            ["al"], "*P.r", [], "", "", "a"),
    "Gen": ("Gen[R] S2", "let p = pool[al](); let b = gen_new(p, S2 { r: &mut n });",
            "destroy p;", ["al"], "*(*[pn] P).r", ["pn"], "", "destroy p;", "p"),
    "Mutex": ("Mutex[S2]", "let b = mutex(S2 { r: &mut n });", "", [],
              "l.with_lock(&P, |q: &mut S2| -> Int { *(*q).r })", ["l"], "", "", None),
}
REACH = {
    # name: (type prefix, setup, arg, place of the handle over X, pass, copy)
    "v": ("", "", "b", "X", "X", None),
    "s": ("&", "", "&b", "(*X)", "X", None),
    "m": ("&mut ", "", "&mut b", "(*X)", "&mut *X", None),
    "ms": ("&mut &", "let rb = &b;", "&mut rb", "(**X)", "&mut *X", ("*X", "&", "")),
    "sm": ("& &mut ", "let rb = &mut b;", "&rb", "(**X)", "X", None),
    "ss": ("& &", "let rb = &b;", "&rb", "(**X)", "X", ("*X", "&", "")),
    "mm": ("&mut &mut ", "let rb = &mut b;", "&mut rb", "(**X)", "&mut *X", None),
}
for (hn, (hty, make, td, caps, rd, uc, cons, vtd, reg)), (rn, (pre, st, arg, pl, ps, cp)) in \
        itertools.product(HANDLES.items(), REACH.items()):
    ty = f"{pre}{hty}"
    read = rd.replace("P", pl).replace("&(*X)", "&*X").replace("&(**X)", "&**X")
    copy = None
    if cp:
        copy = (cp[0], f"&{hty}", rd.replace("P", "(*C)").replace("&(*C)", "&*C"))
    SHAPES[f"{hn}-{rn}"] = shape(
        [S2], ty, f"let n = 1; {make} {st}".strip(), arg, vtd if rn == "v" else td,
        reads=[read], copy=copy, pass_=ps, caps=caps, ucaps=uc,
        consume=cons.replace("P", "X") if rn == "v" else "",
        ccaps=["f"] if cons and rn == "v" else [], region=reg)


def body(sh, kind, x):
    """A body over received value `x`: (statements and Int tail, or the copy itself)."""
    sub = lambda s: s.replace("X", x)  # noqa: E731
    cons = sub(sh["consume"]) + " " if sh["consume"] else ""
    if kind == "nothing":
        return f"{cons}0"
    if kind == "read":
        rs = [sub(r) for r in (sh["sreads"] if x.startswith("self.") and sh["sreads"] else sh["reads"])]
        lets = " ".join(f"let k{i} = {r};" for i, r in enumerate(rs))
        tail = " +% ".join(f"k{i}" for i in range(len(rs))) or "0"
        return f"{lets} {cons}{tail}".strip()
    if kind == "copy":
        e, _, rc = sh["copy"]
        return f"let cc = {sub(e)}; {rc.replace('C', 'cc')}"
    if kind == "pass":
        gn = f"[{', '.join(sh['ccaps'])}]" if sh["ccaps"] else ""
        return f"g{gn}({sub(sh['pass_'])})"
    raise ValueError(kind)


def caplist(names):
    return ", ".join(CAPS[n] for n in names)


def program(unit, sh, kind):
    reg = sh["region"]
    at = lambda t, r: t.replace("[R]", f"[{r}]")  # noqa: E731
    ty = at(sh["ty"], "_")
    # Returning the copy: units with a result; main reads through it. A handler over a region
    # parameter reads it in the clause.
    ret = kind == "copy" and (unit in ("fn", "closure-cb", "dyn", "within")
                              or (unit == "tail" and not reg))
    reads = kind == "read" or (kind == "copy" and not ret)
    # A returned copy takes the capabilities its own expression names (`buf_get_checked[pn]`).
    uc = (sh["ucaps"] if reads else [c for c in sh["ucaps"] if ret and f"[{c}]" in sh["copy"][0]]) \
        + sh["ccaps"]
    ucs = f"[{caplist(uc)}]" if uc else ""
    ucn = f"[{', '.join(uc)}]" if uc else ""
    mcaps = sorted(sh["caps"] | set(uc) | set(sh["ccaps"]) | (set(sh["ucaps"]) if ret else set())
                   | ({"al"} if unit == "dyn" else set()))
    m = f"[{caplist(mcaps)}]" if mcaps else ""
    pre = "\n".join(dict.fromkeys(sh["decls"])) + "\n"
    if kind == "pass":
        gc = f"[{caplist(sh['ccaps'])}]" if sh["ccaps"] else ""
        pre += f"fn g{gc}(x: {ty}) -> Int {{ {body(sh, 'nothing', 'x')} }}\n"
    rt = at(sh["copy"][1], "_") if ret else "Int"
    use = (lambda call: f"{{ let cc = {call}; {sh['copy'][2].replace('C', 'cc')} }}") if ret \
        else (lambda call: call)
    main = lambda call: f"fn main{m}() -> Int {{ {sh['setup']} let v = {call}; {sh['td']} v }}\n"  # noqa: E731
    if ret:
        bx = sh["copy"][0].replace("X", "x")
    else:
        bx = body(sh, kind, "x")
    # The type as main's code names it, where a region parameter is main's local region.
    mty, mrt = at(sh["ty"], reg or "_"), at(rt, reg or "_")
    if unit == "fn":
        return pre + f"fn f{ucs}(x: {ty}) -> {rt} {{ {bx} }}\n" + main(use(f"f{ucn}({sh['arg']})"))
    if unit == "fn-generic":
        # `T: forget` is never written `destroy`d: each body ends it with `forget`.
        if kind == "pass":
            pre = pre.replace(f"fn g(x: {ty}) -> Int {{ 0 }}", "fn g<T: forget>(x: T) -> Int { forget x; 0 }")
            gb = "g<T>(x)"
        else:
            gb = "forget x; 0"
        return (pre + f"fn f<T: forget>(x: T) -> Int {{ {gb} }}\n"
                + main(f"f<{mty}>({sh['arg']})"))
    if unit == "closure-cb":
        q = "<q: region>" if reg else ""
        aty, art = at(sh["ty"], "q"), at(rt, "q")
        return (pre + f"fn app{q}(g: fn({aty}) -> {art}, x: {aty}) -> {art} {{ g(x) }}\n"
                + main(use(f"app(|x: {mty}| -> {mrt} {{ {bx} }}, {sh['arg']})")))
    if unit == "dyn":
        # `dd`: the shapes' own boxed closure is main's `d` (`dyn-v`, `dyn-s`).
        return pre + main(use(f"{{ let dd = dyn[al] |x: {mty}| -> {mrt} {{ {bx} }}; "
                              f"let u = dd({sh['arg']}); destroy[al] dd; u }}"))
    if unit in ("tail", "once", "linear", "fallible", "raise", "canon"):
        # A canonical clause is a trait op's, `tail` or `fallible`: `fallible` where its body may
        # panic, since a `tail` one takes no abort edge (R-Canon's trait bound).
        k = ("fallible" if "pn" in uc else "tail") if unit == "canon" else unit
        eff, hdr = ("Poke<Self_>", "Poke<Int>") if unit == "canon" else ("Poke", "Poke")
        hty = ty
        if k in ("once", "linear"):
            cl = f"{k} poke(x: {hty}) cont kk {{ let q = {{ {bx} }}; resume kk(q) }}"
        else:
            cl = f"{k} poke(x: {hty}) {{ {bx} }}"
        # A canonical handler's capabilities are its op's trait row, supplied at the installation
        # in row order (R-Canon clause 4).
        row = f" row {{{', '.join(CAPS[n].split(': ')[1] for n in uc)}}}" if unit == "canon" and uc else ""
        canon = "canon Poke<Int> = HP;\n" if unit == "canon" else ""
        inst = f"canon Poke<Int>{ucn}" if unit == "canon" else f"HP{ucn}"
        return (pre + f"effect {eff} {{ {k} op poke(x: {ty}) -> {rt}{row}; }}\n"
                f"handler HP{ucs} for {hdr} {{ {cl} }}\n{canon}"
                + main(use(f"with hc = {inst} {{ hc.poke({sh['arg']}) }}")))
    if unit == "within":
        return (pre + "limit soft = names only {Panic, Lock, Free} ground {heap, block, halt, diverge};\n"
                f"fn f{ucs}(x: {ty}) -> {rt} {{ within soft {{ {bx} }} }}\n"
                + main(use(f"f{ucn}({sh['arg']})")))
    if unit == "glue":
        bs = body(dict(sh, consume=""), kind, "self.h")
        # A field names only `home` or `heap`.
        gty = at(sh["ty"], "home")
        return (pre + f"struct G: destruct {{ h: {gty} }} drop{ucs} {{ let z = {{ {bs} }}; }}\n"
                + main(f"{{ let s = G {{ h: {sh['arg']} }}; destroy s; 0 }}"))
    if unit == "finally":
        # A state field is destroyed through a local (`destroy self.h` names no value, W-Name);
        # `slot_drop` takes the state field itself (R-ContCapture).
        hcons = "let hh = self.h; " + sh["consume"].replace("X", "hh") \
            if sh["consume"].startswith("destroy") else sh["consume"]
        bs = body(dict(sh, consume=hcons), kind, "self.h")
        # `let hh = self.h;` ends the state field, unless the body consumed or moved it (a `match`
        # on it, a pass by value: W-Move) or it is a fn value, which no `let` binds (W-FnValue).
        moved = sh["consume"] or sh["ty"].startswith("fn(") \
            or re.search(r"(?<![&*\w.])self\.h(?![\w.(])", bs)
        fin = "let z = { " + bs + " };" + ("" if moved else " let hh = self.h;")
        hq = "<q: region>" if reg else ""
        return (pre + "effect Poke { tail op poke() -> Int; }\n"
                f"handler HP{hq}{ucs}(mut h: {at(sh['ty'], 'q')}) for Poke "
                f"{{ tail poke() {{ 0 }} finally {{ {fin} }} }}\n"
                + main(f"with hc = HP{ucn}({sh['arg']}) {{ hc.poke() }}"))
    raise ValueError(unit)


# The `spawn_local` child unit (`child`) is retired with same-thread children (decision 13272).
UNITS = ["fn", "fn-generic", "closure-cb", "dyn", "tail", "once", "linear", "fallible", "raise",
         "canon", "finally", "glue", "within"]
BODIES = ["nothing", "read", "copy", "pass"]


def programs():
    progs = {}
    for unit, (sn, sh), kind in itertools.product(UNITS, SHAPES.items(), BODIES):
        if kind == "copy" and not sh["copy"]:
            continue
        if kind == "pass" and not sh["pass_"]:
            continue
        if kind == "read" and not sh["reads"]:
            continue
        if unit == "fn-generic" and kind in ("read", "copy"):
            continue
        # A clause's region parameter is fixed only by state it is given: a clause cannot receive
        # a `Ref` or `Gen` of a region its handler does not name.
        if sh["region"] and unit in ("tail", "once", "linear", "fallible", "raise", "canon"):
            continue
        # A by-value owner whose consumption frees `heap` (`ccaps`: `Free[heap]`) or diverges has
        # no canonical clause: a canonical handler takes no `Free` of a named region, and a trait
        # row no `diverge` (R-Canon).
        if sh["consume"] and unit == "canon":
            continue
        # A canonical clause calling a `dyn` closure it receives needs `portable` and `quiet`,
        # which an unknown closure is not (R-Canon, `canon--dyn-s--read`): no row of this matrix.
        if unit == "canon" and sn.startswith("dyn-") and kind == "read":
            continue
        # A `Slots` table only as `finally`'s state; a generic `T: forget` takes no owner a
        # `consume` ends (R-TypeBound); a fn value is no closure's parameter (W-FnValue: closures
        # take no callbacks), no struct field built from a closure literal (`glue`), and in
        # handler state is neither called (`self.h(1)` names a capability, W-Name) nor handed on
        # (W-FnValue, `finally--fn-v--pass`).
        if sn == "slots-v" and unit != "finally":
            continue
        if unit == "fn-generic" and sh["consume"]:
            continue
        if sn == "fn-v" and (unit in ("closure-cb", "dyn", "glue")
                             or (unit == "finally" and kind != "nothing")):
            continue
        # A closure parameter or handler state binder brands the arena it reaches anew
        # (`&mut Arena[x]` against main's `Arena[a]`, W-Type, `closure-cb--own-m--nothing`).
        if sn == "own-m" and unit in ("closure-cb", "finally"):
            continue
        name = f"{unit}--{sn}--{kind}"
        p = program(unit, sh, kind)
        if p is not None:
            progs[name + ".w"] = p
    return progs


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"entry-identity-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
