#!/usr/bin/env python3
"""Route matrix of decision 7680 (R-Loan clause 15: the shared loans a write through a copied
`&mut` passes end once it is walked, however the call operand reaching it is spelled): a handle
whose payload holds an `&mut` is held somewhere, the `&mut` value leaves the payload into a local
`q`, `q` is handed to a writer at some `&mut` level, and something observes the target. Under
design decision 82 (W-Type clauses 15, 19, 20) the `&mut` held on a shared-reached path is a
shared borrow there, so the copy-out is W-Type; the twins of decision 7731 pin what the kernel
keeps: the same chains on an exclusive path (`mb`, `ms`, `lmb`), the `&mut` reborrowed `&mut *E`
or `&*E` and read, and the payload's own field written in place.

Subject rules: R-Escape R-Loan R-SharedState R-Spawn R-Store W-Type

usage: routes.py --emit DIR (writes DIR/walked-operand-<row>.w); `just matrices walked-operand`
checks every program and runs the monitors over the accepted ones (scripts/matrices.py,
tests/matrices/list.txt).

Program `<holder>-<leave>-<op>-<writer>-<obs>`:
  holder  what holds the payload `S2 { r: &mut n, v: 0 }`, received or local: `rc` a parameter
          `&Rc[heap] S2`; `rr` a parameter `& &Rc[heap] S2`; `gen` `&Gen[r] S2`; `ref`
          `&Ref[r] S2`; `box` `&Box[heap] S2` (no handle: frozen storage, the control); `lrc` a
          local `x = &b` in `main`; `lrr` a local `x = &rb`, `rb = &b` (`& &Rc`); `st` handler
          state `h: &Rc[heap] S2` read in a tail clause; `sf` a struct field, `y.f` of a by-value
          parameter `y: HB`. Exclusive paths, where the held `&mut` stays exclusive: `mb` a
          parameter `&mut Box[heap] S2`; `ms` a parameter `&mut S2`; `lmb` a local
          `x = &mut b`, `b` a `Box[heap] S2`.
  leave   how the payload's `&mut` value `E` leaves into `q`: `copy` `let q = E`; `blk`
          `let q = { E }`; `mat` a binder of `match Some(E)`; `rb` the reborrow
          `let q = &mut *E`. Two leaves hand on no `&mut` of `E`, with op `q` only: `shr` the
          shared reborrow `let q = &*E`, which writers `ro` and `clo` read; `inp` no leave, the
          payload's own field `v` written in place by writer `bi` (`P.v = 5`) or `rep`
          (`replace(&mut P.v, 5)`, a built-in that writes and returns), observed through `P.v`.
  op      the operand and the writer's `&mut` depth: `q` (depth 1); `aq` `&mut q`, `lm`
          `let m = &mut q; m`, `rm` `let m = &mut q; &mut *m` (depth 2); `am`
          `let m = &mut q; &mut m` (depth 3; `&mut &mut q` is no program, `&mut q` being no
          place, W-Type); `hm` `Hm { m: &mut q }` handed by value (`Hm.m: &mut &mut Int`).
  writer  who writes the target at that depth: `fn` the callee; `fn2` a callee two calls down;
          `rep` a callee writing by the built-in `replace`; `bi` `replace` at the call site on
          the `&mut Int` the operand reaches (`q`, `*m`, `**mm`; ops `q`, `lm`, `am` only);
          `clo` a closure called by name handed the operand; `cbk` a closure handed with it to
          a callee calling it; `ro` a callee that only reads (the precision guard).
  obs     `after` a read `*E` through the handle after; `shb` a shared reborrow `&*E` taken
          before the leave, read after; `caller` the caller holding `&b` across the call and
          reading through it after (received holders only); `none` (the precision guard).
"""
import os, sys

S = ("struct S2: forget { r: &mut Int, v: Int }\n"
     "struct Hm: forget { m: &mut &mut Int }\n")
LIT = "S2 { r: &mut n, v: 0 }"

# holder: (unit, the handle's type, the payload place over `X`, setup in `main`, the argument,
#          teardown, the unit's capabilities, main's capabilities, the caller's read over `cb`)
H = {
    "rc": ("fn", "&Rc[heap] S2", "(*X)", f"let b = rc[al]({LIT});", "&b", "destroy b;",
           [], ["al: Alloc"], "(*cb)"),
    "rr": ("fn", "& &Rc[heap] S2", "(**X)", f"let b = rc[al]({LIT}); let rb = &b;",
           "&rb", "destroy b;", [], ["al: Alloc"], "(*cb)"),
    "gen": ("fn", "&Gen[r] S2", "(*[pn] *X)", f"let pl = pool[al](); let b = gen_new(pl, {LIT});",
            "&b", "destroy pl;", ["pn: Panic"], ["al: Alloc", "pn: Panic"], "(*[pn] *cb)"),
    "ref": ("fn", "&Ref[r] S2", "(*X)", f"let ar = arena[al](); let b = alloc_ref(ar, {LIT});",
            "&b", "", [], ["al: Alloc"], "(*cb)"),
    "box": ("fn", "&Box[heap] S2", "(*X)", f"let b = new[al] {LIT};", "&b",
            "destroy[fr] b;", [], ["al: Alloc", "fr: Free"], "(*cb)"),
    "lrc": ("local", None, "(*x)", f"let b = rc[al]({LIT}); let x = &b;", None,
            "destroy b;", [], ["al: Alloc"], None),
    "lrr": ("local", None, "(**x)", f"let b = rc[al]({LIT}); let rb = &b; let x = &rb;",
            None, "destroy b;", [], ["al: Alloc"], None),
    "st": ("clause", "&Rc[heap] S2", "(*self.h)", f"let b = rc[al]({LIT});", "&b",
           "destroy b;", [], ["al: Alloc"], "(*cb)"),
    "sf": ("byval", "&Rc[heap] S2", "(*y.f)", f"let b = rc[al]({LIT});", "&b",
           "destroy b;", [], ["al: Alloc"], "(*cb)"),
    "mb": ("fn", "&mut Box[heap] S2", "(*X)", f"let b = new[al] {LIT};", "&mut b",
           "destroy[fr] b;", [], ["al: Alloc", "fr: Free"], "(*cb)"),
    "ms": ("fn", "&mut S2", "(*X)", f"let b = {LIT};", "&mut b", "", [], [], "(*cb)"),
    "lmb": ("local", None, "(*x)", f"let b = new[al] {LIT}; let x = &mut b;", None,
            "destroy[fr] b;", [], ["al: Alloc", "fr: Free"], None),
}
LEAVES = ("copy", "blk", "mat", "rb", "shr", "inp")
# op: (depth, statements before the call, the operand)
OPS = {
    "q": (1, "", "q"),
    "aq": (2, "", "&mut q"),
    "lm": (2, "let m = &mut q; ", "m"),
    "rm": (2, "let m = &mut q; ", "&mut *m"),
    "am": (3, "let m = &mut q; ", "&mut m"),
    "hm": ("h", "", "Hm { m: &mut q }"),
}
WRITERS = ("fn", "fn2", "rep", "bi", "clo", "cbk", "ro")
OBSS = ("after", "shb", "caller", "none")
# The writers of the leaves that hand on no `&mut` of `E` (op `q` only).
NO_MUT = {"shr": ("ro", "clo"), "inp": ("bi", "rep")}

# depth: (the parameter type, a write through `{m}`, a `replace` write, a read)
DEPTH = {
    1: ("&mut Int", "*{m} = 5", "let o = replace({m}, 5);", "let t = *{m};"),
    2: ("&mut &mut Int", "**{m} = 5", "let o = replace(*{m}, 5);", "let t = **{m};"),
    3: ("&mut &mut &mut Int", "***{m} = 5", "let o = replace(**{m}, 5);", "let t = ***{m};"),
    "h": ("Hm", "**{m}.m = 5", "let o = replace(*{m}.m, 5);", "let t = **{m}.m;"),
}
# `bi`: the `&mut Int` the operand reaches, spelled at the call site.
BUILTIN = {"q": "", "lm": "let m = &mut q; ", "am": "let m = &mut q; let mm = &mut m; "}
BUILTIN_AT = {"q": "q", "lm": "*m", "am": "**mm"}


def caps(cs):
    return f"[{', '.join(cs)}]" if cs else ""


def args(cs):
    return "[" + ", ".join(c.split(":")[0] for c in cs) + "]" if cs else ""


def call(op, writer, items):
    """The statements handing `q` to `writer` as `op` says, adding the items they name."""
    d, pre, a = OPS[op]
    ty, wr, rp, rd = DEPTH[d]
    sfx = d
    if writer == "bi":
        if op not in BUILTIN:
            return None
        return f"{BUILTIN[op]}let o = replace({BUILTIN_AT[op]}, 5);"
    w = f"fn w{sfx}(m: {ty}) -> Unit {{ {wr.format(m='m')} }}"
    if writer == "fn":
        items.append(w)
        return f"{pre}w{sfx}({a});"
    if writer == "fn2":
        items += [w, f"fn v{sfx}(m: {ty}) -> Unit {{ w{sfx}(m) }}"]
        return f"{pre}v{sfx}({a});"
    if writer == "rep":
        items.append(f"fn p{sfx}(m: {ty}) -> Unit {{ {rp.format(m='m')} }}")
        return f"{pre}p{sfx}({a});"
    if writer == "ro":
        items.append(f"fn r{sfx}(m: {ty}) -> Unit {{ {rd.format(m='m')} }}")
        return f"{pre}r{sfx}({a});"
    lam = f"|m: {ty}| -> Unit {{ {wr.format(m='m')} }}"
    if writer == "clo":
        return f"{pre}let k = {lam}; k({a});"
    if writer == "cbk":
        items.append(f"fn ap{sfx}(g: fn({ty}) -> Unit, m: {ty}) -> Unit {{ g(m) }}")
        return f"{pre}ap{sfx}({lam}, {a});"
    raise ValueError(writer)


def no_mut(lv, writer, p, e, items):
    """The statements of leave `shr` or `inp` for `writer`, over payload place `p`."""
    if lv == "shr":
        if writer == "ro":
            items.append("fn rs(m: &Int) -> Unit { let t = *m; }")
            return f"let q = &*{e}; rs(q);"
        return f"let q = &*{e}; let k = |m: &Int| -> Unit {{ let t = *m; }}; k(q);"
    if writer == "bi":
        return f"{p}.v = 5;"
    return f"let o = replace(&mut {p}.v, 5);"


def program(hn, lv, op, writer, obs):
    unit, ty, pt, setup, arg, td, ucaps, mcaps, cread = H[hn]
    if obs == "caller" and cread is None:
        return None
    if lv in NO_MUT and (op != "q" or writer not in NO_MUT[lv]):
        return None
    items = [S]
    x = {"fn": "x", "local": "x", "clause": "self.h", "byval": "y.f"}[unit]
    p = pt.replace("X", x) if unit == "fn" else pt
    # What is written and observed: the held `&mut`'s target, or the payload's own `v`.
    e, seen, rd = (f"{p}.v", f"{p}.v", "") if lv == "inp" else (f"{p}.r", f"*{p}.r", "*")
    if lv in NO_MUT:
        leave = no_mut(lv, writer, p, e, items)
    else:
        st = call(op, writer, items)
        if st is None:
            return None
        if lv == "copy":
            leave = f"let q = {e}; {st}"
        elif lv == "blk":
            leave = f"let q = {{ {e} }}; {st}"
        elif lv == "rb":
            leave = f"let q = &mut *{e}; {st}"
        else:
            leave = f"match Some<&mut Int>({e}) {{ Some(q) => {{ {st} }}, None => () }};"
    shb = f"let s = &{rd}{e}; " if obs == "shb" else ""
    res = {"after": seen, "shb": "*s", "caller": "0", "none": "0"}[obs]
    body = f"{shb}{leave} {res}"
    cseen = f"{cread}.v" if lv == "inp" else f"*{cread}.r"
    hold = (f"let cb = &b; ", f" let u = {cseen};") if obs == "caller" else ("", "")
    gen = "<r: region>" if "[r]" in (ty or "") else ""
    out = "\n".join(dict.fromkeys(items)) + "\n"
    main = lambda c: (f"fn main{caps(mcaps)}() -> Int {{ let n = 0; {setup} {hold[0]}let v = {c};"
                      f"{hold[1]} {td} v }}\n")
    if unit == "fn":
        return out + f"fn f{gen}{caps(ucaps)}(x: {ty}) -> Int {{ {body} }}\n" + main(f"f{args(ucaps)}({arg})")
    if unit == "byval":
        return (out + f"struct HB: forget {{ f: {ty} }}\n"
                f"fn f(y: HB) -> Int {{ {body} }}\n" + main(f"f(HB {{ f: {arg} }})"))
    if unit == "clause":
        return (out + "effect Poke { tail op poke() -> Int; }\n"
                f"handler HP(h: {ty}) for Poke {{ tail poke() {{ {body} }} }}\n"
                + main(f"with c = HP({arg}) {{ c.poke() }}"))
    if unit == "local":
        return out + f"fn main{caps(mcaps)}() -> Int {{ let n = 0; {setup} let v = {{ {body} }}; {td} v }}\n"
    raise ValueError(unit)


def programs():
    for hn in H:
        for lv in LEAVES:
            for op in OPS:
                for writer in WRITERS:
                    for obs in OBSS:
                        src = program(hn, lv, op, writer, obs)
                        if src is not None:
                            yield f"{hn}-{lv}-{op}-{writer}-{obs}", src


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for row, src in programs():
        with open(os.path.join(sys.argv[2], f"walked-operand-{row}.w"), "w") as f:
            f.write(src)


if __name__ == "__main__":
    main()
