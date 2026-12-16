#!/usr/bin/env python3
"""r7100 LoanHandleField hunt (rule 42; decisions 7210-7214): a shared borrow of handle storage
(handler state, an `Rc` or region cell payload, a pool node, a `Mutex` payload) whose type holds
an `&mut` made outside the handle, the target then written through that `&mut`, and the target
read through the borrow: the MonitorHandles stream's five holes and every route around them.

Axes: handle kind (`KIND`) x how the shared borrow is taken (`FORM`) x what the borrowed field
holds (`CONTENT`) x how the write happens (`ROUTES`) x order (`bwr`: borrow, write, read; `brw`:
borrow, read, write; `wbr`: write, borrow, read). Combinations that cannot be spelled are not
generated. A program is named `{kind}-{form}-{content}-{route}-{order}`. Form `op` borrows the
field through an op that lends it inward: `peek(|y| …)` hands the callback `&` of the field, and
the code the order puts under the borrow runs in the callback (a borrow of handler state leaves
no clause, R-HandOut clause 8).

Subject rules: R-Loan R-ShapeStable R-SharedState R-Spawn R-Store W-Type

usage: routes.py --emit DIR (writes `DIR/loan-handle-field-<row>.w`); `just matrices loan-handle-field` checks every
program and runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt). Results
history: `spikes/r7100-loan/hunt-handle-field/`.
"""
import itertools
import os
import re
import sys

# --- what the borrowed field holds: S's fields, the handler parameters holding the same, the
# locals they borrow, S's value, the handler's arguments, teardown, the borrowed field and its
# type, the read through `y` (a borrow of the field) and through `w` (a borrow of the payload
# whole), and the write as a statement over the payload place `{P}`.
CONTENT = {
    "mut": ("r: &mut Int", "mut r: &mut Int", "let n = 0;", "S { r: &mut n }", "&mut n", "",
            "r", "&mut Int", "**y", "*(*w).r", "*{P}.r = 5;"),
    "struct": ("s: In", "mut s: In", "let n = 0;", "S { s: In { r: &mut n } }",
               "In { r: &mut n }", "", "s", "In", "*(*y).r", "*(*w).s.r", "*{P}.s.r = 5;"),
    "mutmut": ("r: &mut &mut Int", "mut r: &mut &mut Int", "let n = 0; let m = &mut n;",
               "S { r: &mut m }", "&mut m", "", "r", "&mut &mut Int", "***y", "**(*w).r",
               "**{P}.r = 5;"),
    "two-same": ("r: &mut Int, t: &mut Int", "mut r: &mut Int, mut t: &mut Int",
                 "let n = 0; let k = 0;", "S { r: &mut n, t: &mut k }", "&mut n, &mut k", "",
                 "r", "&mut Int", "**y", "*(*w).r", "*{P}.r = 5;"),
    "two-other": ("r: &mut Int, t: &mut Int", "mut r: &mut Int, mut t: &mut Int",
                  "let n = 0; let k = 0;", "S { r: &mut n, t: &mut k }", "&mut n, &mut k", "",
                  "r", "&mut Int", "**y", "*(*w).r", "*{P}.t = 5;"),
    "own-field": ("r: &mut Int, x: Int", "mut r: &mut Int, mut x: Int", "let n = 0;",
                  "S { r: &mut n, x: 0 }", "&mut n, 0", "", "r", "&mut Int", "**y", "*(*w).r",
                  "{P}.x = 5;"),
    # An `&mut` made inside a handle (`q0`'s payload), written through it or through `q0`.
    "inside": ("r: &mut Int", "mut r: &mut Int", "let q0 = rc[al](A { a: 0 });",
               "S { r: &mut (*q0).a }", "&mut (*q0).a", "destroy q0;", "r", "&mut Int", "**y",
               "*(*w).r", "*{P}.r = 5;"),
    "inside-own": ("r: &mut Int", "mut r: &mut Int", "let q0 = rc[al](A { a: 0 });",
                   "S { r: &mut (*q0).a }", "&mut (*q0).a", "destroy q0;", "r", "&mut Int",
                   "**y", "*(*w).r", "(*q0).a = 5;"),
    # Element and view forms: an array of structs holding the `&mut`.
    "arr": ("a: Array[1] In", "mut a: Array[1] In", "let n = 0;", "S { a: [In { r: &mut n }] }",
            "[In { r: &mut n }]", "", "a", "Array[1] In", None, "{ let e = array_ref(&(*w).a, 0usize); *(*e).r }",
            "{ let e = array_mut(&mut {P}.a, 0usize); *(*e).r = 5 };"),
    # `match &` payload binders: an `Option` holding the `&mut`.
    "opt": ("o: Option<&mut Int>", "mut o: Option<&mut Int>", "let n = 0;",
            "S { o: Some<&mut Int>(&mut n) }", "Some<&mut Int>(&mut n)", "", "o",
            "Option<&mut Int>", "**y", None,
            "match &mut {P}.o { Some(m) => { **m = 5 }, None => () };"),
}

# --- how the shared borrow is taken: a statement binding `y` (or `w`, `g`), or an (open,
# close) wrapper; which read follows; the contents it combines with (None: all but `arr`, `opt`)
FORM = {
    "field": ("let y = &{F};", "y", None),
    "whole": ("let w = &{P};", "w", None),
    "match": (("match &{F} { Some(y) => {", "}, None => 0 }"), "y", {"opt"}),
    "call": ("let y = idr(&{F});", "y", None),
    "elem": ("let y = array_ref(&{F}, 0usize);", "elem", {"arr"}),
    "view": ("let y = array_view(&{F});", "view", {"arr"}),
    "op": (None, "y", None),  # lent inward: `op_body`
    "closure": ("let g = || -> Int {{ {RD} }};", "g", None),
}
READ_ELEM = "*(*y).r"
READ_VIEW = "{ let e = slice_ref<In>(y, 0usize); *(*e).r }"
# What the closure form reads: the target, through the field.
CLOSURE_READ = {"mut": "*{P}.r", "struct": "*{P}.s.r", "mutmut": "**{P}.r", "two-same": "*{P}.r",
                "two-other": "*{P}.r", "own-field": "*{P}.r", "inside": "*{P}.r",
                "inside-own": "*{P}.r"}

# --- handle kinds outside a handler: (setup with {V} S's value, the payload place, teardown,
# caps). `state`, `state-shared`: the code runs in a clause of a handler whose state holds S's
# fields (exclusive, `shared` receiver); `state-rc`: in a clause of one holding `&Rc[heap] S`.
KIND = {
    "state": None, "state-shared": None, "state-rc": None,
    "rc": ("let q = rc[al]({V});", "(*q)", "destroy q;", {"al"}),
    "ref": ("let ar = arena[al](); let q = alloc_ref(ar, {V});", "(*q)", "", {"al"}),
    "rc-rc": ("let q = rc[al](S3 { c: rc[al]({V}) });", "(*(*q).c)", "destroy q;", {"al"}),
    "ref-ref": ("let ar = arena[al](); let q = alloc_ref(ar, R3 { c: alloc_ref(ar, {V}) });",
                "(*(*q).c)", "", {"al"}),
    "gen": ("let pl = pool[al](); let q = gen_new(pl, {V});", "(*[pa] q)", "destroy pl;", {"al"}),
    "mutex": ("let mx = mutex({V});", "(*p)", "destroy mx;", {"lk"}),
    "box": ("let q = new[al] {V};", "(*q)", "destroy[fr] q;", {"al", "fr"}),
}

# --- per kind outside a handler, the handle a route writes through: (how a copy is made, its
# payload place, teardown, the type a callee, clause, glue or `finally` is handed a borrow of
# (as a parameter, as a struct field), the borrow handed)
ALIAS = {
    "rc": ("let q2 = rc_clone(&q);", "(*q2)", "destroy q2;", "&Rc[heap] S", "&Rc[heap] S", "&q"),
    "ref": ("let q2 = q;", "(*q2)", "", "&Ref[_] S", "&Ref[home] S", "&q"),
    "rc-rc": ("let q2 = rc_clone(&(*q).c);", "(*q2)", "destroy q2;", "&Rc[heap] S",
              "&Rc[heap] S", "&(*q).c"),
    "ref-ref": ("let q2 = (*q).c;", "(*q2)", "", "&Ref[_] S", "&Ref[home] S", "&(*q).c"),
    "box": (None, None, None, "&mut Box[heap] S", "&mut Box[heap] S", "&mut q"),
}
ROUTES = ("direct", "callee-mut", "copy", "callee", "clause", "glue", "finally")
ORDERS = ("bwr", "brw", "wbr")
STATE = ("state", "state-shared", "state-rc")


def order_body(order, borrow, write, read):
    """The statements and result of `order`; `borrow` a statement or an (open, close) pair."""
    def wrap(stmts, e):
        if isinstance(borrow, tuple):
            return [f"{borrow[0]} {' '.join(s for s in stmts if s)} {e} {borrow[1]}"]
        return [borrow] + stmts + [e]
    if order == "bwr":
        return wrap([write], read)
    if order == "brw":
        return wrap([f"let v = {read};", write], "v")
    return [write] + wrap([], read)


def op_body(order, op, fty, write, read):
    """`order_body` of form `op`: the borrow `y` is the parameter of `{op}.peek`'s callback, whose
    body is the code under the borrow."""
    def peek(e):
        return f"{op}.peek(|y: &{fty}| -> Int {{ {e} }})"
    if order == "bwr":
        return [peek(f"{write} {read}")]
    if order == "brw":
        return [f"let v = {peek(read)};", write, "v"]
    return [write, peek(read)]


def block(parts):
    return "{ " + " ".join(p for p in parts if p) + " }"


def callee_write(stmt):
    """The write statement over `{P}` turned into one through a `set` callee, or None."""
    m = re.fullmatch(r"(\**[^*{].*) = 5;", stmt)
    return f"set(&mut {m.group(1)});" if m else None


def program(kind, form, c, route, order):
    (fields, hparams, locals_, sval, hargs, teardown, fname, fty, ry, rw, wstmt) = CONTENT[c]
    fborrow, rkey, only = FORM[form]
    if only is None and c in ("arr", "opt") or only is not None and c not in only:
        return None
    state = kind in STATE
    caps = {"al"} if "q0" in locals_ else set()
    if state and "q0" in wstmt or state and kind != "state-rc" and form == "whole":
        return None  # the clause names no `q0`; handler state is no value borrowed whole
    if form == "op" and kind not in ("state", "state-shared", "rc", "ref"):
        return None
    if kind == "mutex" and (route not in ("direct", "callee-mut") or form == "op"):
        return None
    if kind == "gen" and route not in ("direct", "callee-mut"):
        return None
    P = {"state-rc": "(*self.h)", "state": "self", "state-shared": "self",
         "mutex": "(*p)"}.get(kind) or KIND[kind][1]
    F = f"{P}.{fname}"
    read = {"y": ry, "w": rw, "elem": READ_ELEM, "view": READ_VIEW, "g": "g()"}[rkey]
    if read is None:
        return None
    its = [
        "struct In: forget { r: &mut Int }",
        "struct A: forget { a: Int }",
        f"struct S: forget {{ {fields} }}",
        "struct S3: destruct { c: Rc[heap] S }",
        "struct R3: forget { c: Ref[home] S }",
        "fn set(r: &mut Int) -> Unit { *r = 5 }",
        f"fn idr(r: &{fty}) -> &{fty} {{ r }}",
        "handler CP for Panic { raise panic(m: Str) { 0 } }",
    ]
    # --- the write, as a statement in the code that borrows.
    W = wstmt.replace("{P}", P)
    if route == "direct":
        write = W
    elif route == "callee-mut":
        write = callee_write(W)
        if write is None:
            return None
    elif state:
        if kind == "state-rc" or route not in ("clause", "finally"):
            return None
        if route == "clause" and form != "op":
            return None
        write = W  # in `poke` (clause) or with the borrow in `finally`
    else:
        a = ALIAS.get(kind)
        if a is None or "q0" in wstmt or form == "op":
            return None
        mk, ap, at, pty, fty_, hval = a
        through = wstmt.replace("{P}", "(**self.h)")
        if route == "copy":
            if mk is None:
                return None
            write = f"{mk} {wstmt.replace('{P}', ap)} {at}"
        elif route == "callee":
            its.append(f"fn pk(b: {pty}) -> Unit {{ {wstmt.replace('{P}', '(**b)')} }}")
            write = f"pk({hval});"
        elif route == "clause":
            its.append("effect Pw { tail op poke() -> Unit; }")
            its.append(f"handler HW(mut h: {pty}) for Pw {{ tail poke() {{ {through} }} }}")
            write = f"with cw = HW({hval}) {{ cw.poke() }};"
        elif route == "glue":
            its.append(f"struct G: destruct {{ h: {fty_} }} drop {{ {through} }}")
            write = f"let gl = G {{ h: {hval} }}; destroy gl;"
        else:  # finally
            its.append("effect Pw { tail op poke() -> Unit; }")
            its.append(f"handler HF(mut h: {pty}) for Pw {{ tail poke() {{ () }} finally {{ {through} }} }}")
            write = f"with cw = HF({hval}) {{ cw.poke() }};"
    # --- the borrow.
    if form == "op":
        borrow = None
    elif isinstance(fborrow, tuple):
        borrow = tuple(x.replace("{F}", F) for x in fborrow)
    else:
        borrow = (fborrow.replace("{F}", F).replace("{P}", P)
                  .replace("{RD}", CLOSURE_READ.get(c, "0").replace("{P}", P))
                  .replace("{{", "{").replace("}}", "}"))
    head = "use std::slice::{index_ref as slice_ref};\n" if form == "view" else ""
    if state:
        shared = " shared" if kind == "state-shared" else ""
        ops = ["tail op poke() -> Int;"] + ([f"tail op peek(f: fn(&{fty}) -> Int) -> Int;"] if form == "op" else [])
        its.append(f"effect Poke {{ {' '.join(ops)} }}")
        hp, ha = ("mut h: &Rc[heap] S", "&q") if kind == "state-rc" else (hparams, hargs)
        if form == "op":
            clauses = f"tail poke() {{ {write} 0 }} tail peek(f: fn(&{fty}) -> Int) {{ f(&{F}) }}"
            mainbody = block(op_body(order, "c", fty, "c.poke();", read))
        else:
            body = block(order_body(order, borrow, write, read))
            clauses = (f"tail poke() {{ 0 }} finally {{ let z = {body}; }}" if route == "finally"
                       else f"tail poke() {body}")
            mainbody = "{ c.poke() }"
        its.append(f"handler HP({hp}) for Poke{shared} {{ {clauses} }}")
        pre, td = locals_, teardown
        if kind == "state-rc":
            caps.add("al")
            pre, td = f"{locals_} let q = rc[al]({sval});", f"destroy q; {teardown}"
        main = [pre, f"let res = with c = HP({ha}) {mainbody};", td, "res"]
    elif kind == "mutex":
        caps.add("lk")
        body = block(order_body(order, borrow, write, read))
        main = [locals_, KIND[kind][0].replace("{V}", sval),
                f"let res = lk.with_lock(&mx, |p: &mut S| -> Int {body});", KIND[kind][2],
                teardown, "res"]
    else:
        setup, _, td, kcaps = KIND[kind]
        caps |= kcaps
        setup = setup.replace("{V}", sval)
        if form == "op":
            hty = ALIAS[kind][3]
            its.append(f"effect Pk {{ tail op peek(f: fn(&{fty}) -> Int) -> Int; }}")
            its.append(f"handler HK(h: {hty}) for Pk {{ tail peek(f: fn(&{fty}) -> Int) {{ f(&(**self.h).{fname}) }} }}")
            body = f"with ck = HK(&q) {block(op_body(order, 'ck', fty, write, read))}"
        else:
            body = block(order_body(order, borrow, write, read))
            if kind == "gen":
                body = f"with pa = CP {body}"
        main = [locals_, setup, f"let res = {body};", td, teardown, "res"]
    params = [p for k, p in (("al", "al: Alloc"), ("fr", "fr: Free"), ("lk", "lk: Lock")) if k in caps]
    p = f"[{', '.join(params)}]" if params else ""
    lines = [l for l in main if l and l.strip()]
    return head + "\n".join(its) + f"\nfn main{p}() -> Int {{\n    " + "\n    ".join(lines) + "\n}\n"


def programs():
    out = {}
    for axes in itertools.product(KIND, FORM, CONTENT, ROUTES, ORDERS):
        src = program(*axes)
        if src is None:
            continue
        out["-".join(axes) + ".w"] = src
    return out


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for row, text in programs().items():
        with open(os.path.join(sys.argv[2], f"loan-handle-field-{row}"), "w") as f:
            f.write(text)


if __name__ == "__main__":
    main()
