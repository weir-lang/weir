#!/usr/bin/env python3
"""r7100 LoanCases hunt (rule 42; decisions 7180, 7200): two matrices of Core W programs over
how a shared borrow is taken, where an `&mut` of the same or an overlapping place lives, how the
write then happens, and in what order.

Soundness matrix (`S-{borrow}-{holder}-{route}-{order}`): the shared borrow's last use is after
the write. Precision matrix (`P-…`): the same axes with the shared borrow's last use before the
`&mut`'s next use, plus the order after-last-use (order mut-first is refused by Rust too, E0502:
the `&mut` is live where the shared borrow is taken). Release matrix (`R-{glue}-{holder}`,
`R-dyn-capture`): see `release_programs`.

Subject rules: R-Escape R-Loan W-Type

usage: routes.py --emit DIR (writes `DIR/loan-hunt-<row>.w`); `just matrices loan-hunt` checks every program and runs
the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt). Results history:
`spikes/r7100-loan/hunt/`.
"""
import itertools
import os
import sys

# --- types an `&mut` may point at: (type, a value to store, its name suffix)
TY = {"Int": ("Int", "5", "i"), "Opt": ("Option<Int>", "None<Int>()", "o"),
      "Arr": ("Array[2] Int", "[5, 5]", "a")}

# --- how the shared borrow is taken: (type key, place decl, `&mut` operand, shared stmt or
# (open, close) wrapping the rest, read of it (an `Int`), reborrow through `x` (or None), items)
BORROW = {
    "ref": ("Int", "let n = 0;", "&mut n", "let w = &n;", "*w", "let w = &*{x};", []),
    "field": ("Int", "let n = P { x: 0, y: 0 };", "&mut n.x", "let w = &n.x;", "*w", "let w = &*{x};", []),
    "whole-over-field": ("Int", "let n = P { x: 0, y: 0 };", "&mut n.x", "let w = &n;", "(*w).x", None, []),
    "match-binder": ("Opt", "let n = Some<Int>(1);", "&mut n",
                     ("match &n { Some(w) => {", "}, None => 0 }"), "*w",
                     None, []),
    "element": ("Arr", "let n = [1, 2];", "&mut n", "let w = array_ref(&n, 0usize);", "*w", None, []),
    "range-call": ("Arr", "let n = [1, 2];", "&mut n",
                   "let w = slice_range<Int>(array_view(&n), 0usize, 1usize);",
                   "if 0usize < w.len { slice_get<Int>(w, 0usize) } else { 0 }", None, []),
    "view": ("Arr", "let n = [1, 2];", "&mut n", "let w = array_view(&n);",
             "if 0usize < w.len { slice_get<Int>(w, 0usize) } else { 0 }", None, []),
    "call-result": ("Int", "let n = 0;", "&mut n", "let w = idr(&n);", "*w", None,
                    ["fn idr(r: &Int) -> &Int { r }"]),
    "op-result": ("Int", "let n = 0;", "&mut n", ("with pk = PkH { let w = pk.pk(&n);", "}"), "*w", None,
                  ["effect Pk { tail op pk(r: &Int) -> &Int; }", "handler PkH for Pk { tail pk(r: &Int) { r } }"]),
    "closure-capture": ("Int", "let n = 0;", "&mut n", "let g = || -> Int { n };", "g()", None, []),
}

# --- where the `&mut` lives: (setup with {M} the operand, the `&mut` place `x`, teardown,
# (open, close) wrapping the rest or None, caps needed, routes it admits or None for every
# generic route)
HOLDER = {
    "local": ("let m = {M};", "m", "", None, set(), None),
    "copy": ("let m0 = {M}; let m = m0;", "m", "", None, set(), None),
    "field": ("let h = Hd{s} {{ r: {M} }};", "h.r", "", None, set(), None),
    "payload": ("let o = Some<&mut {T}>({M});", "m", "", ("match o { Some(m) => {", "}, None => 0 }"), set(), None),
    "box": ("let bx = new[al] Hd{s} {{ r: {M} }};", "(*bx).r", "destroy[fr] bx;", None, {"al", "fr"}, None),
    "rc": ("let b = rc[al](Hd{s} {{ r: {M} }});", "(*b).r", "destroy b;", None, {"al"}, None),
    "rc-rc": ("let b = rc[al](Hh{s} {{ c: rc[al](Hd{s} {{ r: {M} }}) }});", "(*(*b).c).r", "destroy b;", None, {"al"}, None),
    "ref": ("let ar = arena[al](); let b = alloc_ref(ar, Hd{s} {{ r: {M} }});", "(*b).r", "", None, {"al"}, None),
    "ref-ref": ("let ar = arena[al](); let b = alloc_ref(ar, Hr{s} {{ c: alloc_ref(ar, Hd{s} {{ r: {M} }}) }});", "(*(*b).c).r", "", None, {"al"}, None),
    "mutex": ("let mx = mutex(Hd{s} {{ r: {M} }});", None, "destroy mx;", None, {"lk"}, {"lock"}),
    "capture": ("let m = {M}; let f = || -> Unit {{ *m = {V} }};", None, "", None, set(), {"closure-call"}),
    "state": ("", None, "", ("with st = St{s}(Hd{s} {{ r: {M} }}) {", "}"), set(), {"state-op"}),
    "param": ("", "m", "", None, set(), None),
}

# --- how the write happens, given `x` (an `&mut T` place): (statement, items)
ROUTE = {
    "direct": ("*{x} = {V};", []),
    "callee-mut": ("set{s}({x});", []),
    "block": ("set{s}({{ {x} }});", []),
    "if": ("set{s}(if true {{ {x} }} else {{ {x} }});", []),
    "callee-holder": ("poke{s}(h);", []),
    "handle-ref": ("pokeb{s}(&b);", []),
    "dyn": ("let d = dyn[al] |q: &mut {T}| -> Unit {{ *q = {V} }}; d({x}); destroy[fr] d;", []),
    "callback": ("apply{s}({x}, |q: &mut {T}| -> Unit {{ *q = {V} }});", []),
    "op": ("with c = SetH{s} {{ c.set({x}) }};", []),
    "store-builtin": ("let old = replace({x}, {V});", []),
    "lock": ("lk.with_lock(&mx, |p: &mut Hd{s}| -> Unit {{ *p.r = {V} }});", []),
    "closure-call": ("f();", []),
    "state-op": ("st.poke();", []),
}
ROUTE_HOLDER = {"callee-holder": {"field"}, "handle-ref": {"rc", "rc-rc"}}
ORDERS = ("shared-first", "mut-first", "reborrow", "after-last-use")


def items_for(s, T, V):
    return [
        "struct P: forget { x: Int, y: Int }",
        f"struct Hd{s}: forget {{ r: &mut {T} }}",
        f"struct Hh{s}: destruct {{ c: Rc[heap] Hd{s} }}",
        f"struct Hr{s}: forget {{ c: Ref[home] Hd{s} }}",
        f"fn set{s}(r: &mut {T}) -> Unit {{ *r = {V} }}",
        f"fn poke{s}(h: Hd{s}) -> Unit {{ *h.r = {V} }}",
        f"fn pokeb{s}(b: &Rc[heap] Hd{s}) -> Unit {{ *b.r = {V} }}",
        f"fn pokebb{s}(b: &Rc[heap] Hh{s}) -> Unit {{ *(*(*b).c).r = {V} }}",
        f"fn apply{s}(x: &mut {T}, g: fn(&mut {T}) -> Unit) -> Unit {{ g(x) }}",
        f"effect SetE{s} {{ tail op set(x: &mut {T}) -> Unit; }}",
        f"handler SetH{s} for SetE{s} {{ tail set(x: &mut {T}) {{ *x = {V} }} }}",
        f"effect StE{s} {{ tail op poke() -> Unit; }}",
        f"handler St{s}(mut h: Hd{s}) for StE{s} {{ tail poke() {{ *self.h.r = {V} }} }}",
    ]


def program(bk, hk, rk, order, precise):
    """One program, or None when the axes do not combine. `order`: shared-first (the shared
    borrow before the `&mut` is made), mut-first (after it, T1), reborrow (through it, T3),
    after-last-use (precision only: taken after the write, the `&mut`'s last use, while its
    holder still lives, torn down after)."""
    if order == "after-last-use" and not precise:
        return None
    tk, decl, mop, shared, read, rebor, bitems = BORROW[bk]
    T, V, s = TY[tk]
    setup, x, close, wrap, caps, routes = HOLDER[hk]
    if wrap:
        wrap = tuple(w.replace("{s}", TY[tk][2]).replace("{M}", mop).replace("{T}", TY[tk][0])
                     .replace("{{", "{").replace("}}", "}") if "{s}" in w else w for w in wrap)
    if routes is not None and rk not in routes:
        return None
    if routes is None and rk in ("lock", "closure-call", "state-op"):
        return None
    if rk in ROUTE_HOLDER and hk not in ROUTE_HOLDER[rk]:
        return None
    if rk == "callee-holder" or rk == "handle-ref":
        if T != "Int" and rk == "handle-ref":
            return None
    if rk in ("block", "if") and x != "m":
        return None  # a field moved out of its holder is not the hole's form
    if hk == "param" and (order != "reborrow" or rk == "dyn"):
        return None  # nothing names the caller's place there
    if order == "reborrow":
        if rebor is None or x is None:
            return None
        shared, read = rebor.format(x=x), read
    caps = set(caps)
    if rk == "dyn":
        caps |= {"al", "fr"}
    stmt = ROUTE[rk][0].format(x=x, V=V, T=T, s=s)
    if rk == "handle-ref" and hk == "rc-rc":
        stmt = f"pokebb{s}(&b);"
    hs = setup.format(M=mop, T=T, V=V, s=s)
    # Precision: the shared borrow's last use (`t0`) comes before the write.
    use, expr = (f"let t0 = {read};", "t0") if precise else ("", read)

    def block(stmts, e):
        return "{ " + " ".join(x for x in stmts if x) + " " + e + " }"

    def under_shared(stmts, e):
        if isinstance(shared, str):
            return block([shared] + stmts, e)
        return f"{shared[0]} " + " ".join(x for x in stmts if x) + f" {e} {shared[1]}"

    def under_holder(stmts, e):
        return f"{wrap[0]} " + " ".join(x for x in stmts if x) + f" {e} {wrap[1]}" if wrap else block(stmts, e)

    items = items_for(s, T, V) + bitems
    if order == "after-last-use":
        if hk == "param":
            return None
        e = under_holder([stmt], under_shared([], read))
        return finish(items, [decl, hs, f"let res = {e};", close, "res"], caps, bk)
    if hk == "param":
        # The enclosing function takes the `&mut`; `main` hands `&mut n` to it.
        items.append(f"fn inner{s}(m: &mut {T}) -> Int {{ {under_shared([use, stmt], expr)} }}")
        return finish(items, [decl, f"inner{s}({mop})"], caps, bk)
    if order == "shared-first":
        e = under_shared([use, hs, f"let res = {under_holder([stmt], expr)};", close], "res")
        return finish(items, [decl, f"let out = {e};", "out"], caps, bk)
    e = under_holder([], under_shared([use, stmt], expr))
    return finish(items, [decl, hs, f"let res = {e};", close, "res"], caps, bk)


def finish(items, body, caps, bk):
    params = []
    if "al" in caps: params.append("al: Alloc")
    if "fr" in caps: params.append("fr: Free")
    if "lk" in caps: params.append("lk: Lock")
    head = "use std::slice::{range as slice_range, index as slice_get};\n" if bk in ("range-call", "view") else ""
    p = f"[{', '.join(params)}]" if params else ""
    lines = [b for b in body if b]
    return head + "\n".join(items) + f"\nfn main{p}() -> Int {{\n    " + "\n    ".join(lines) + "\n}\n"


# --- Release matrix (decision 7203, R-Loan clause 1 [from Rust's drop check, RFC 1238/1327]): a
# value holding `&mut n` is released while a shared borrow of `n` taken after it lives, and that
# borrow is read after the release. A release uses the borrows the value holds only where code
# it runs can see them: glue kinds `sees` must be rejected (and fire frozen-referent where the
# glue writes), `blind` ones accepted and quiet. Glue kind: (value with {M} the `&mut`, type,
# sees).
RELEASE_ITEMS = [
    "struct HW: destruct { r: &mut Int } drop { *self.r = 7 }",
    "struct HR: destruct { r: &mut Int } drop { let t = *self.r; () }",
    "struct HN: destruct { h: HW }",
    "struct Wrap<T>: destruct { t: T }",
    "struct WrapD<T>: destruct { t: T } drop { () }",
    "struct HP: forget { r: &mut Int }",
    "struct HD: destruct { r: &mut Int }",
    "struct D: destruct { k: Int } drop { () }",
    "struct HB: destruct { r: &mut Int, d: D }",
    "effect E { tail op get() -> Int; }",
    "fn drop_t<T>(x: T) -> Unit { destroy x }",
]
GLUE = {
    "write": ("HW { r: {M} }", "HW", True),
    "read": ("HR { r: {M} }", "HR", True),
    "nested": ("HN { h: HW { r: {M} } }", "HN", True),
    "generic-arg": ("Wrap<HW> { t: HW { r: {M} } }", "Wrap<HW>", True),
    "generic-drop": ("WrapD<HP> { t: HP { r: {M} } }", "WrapD<HP>", True),
    "forget": ("HP { r: {M} }", "HP", False),
    "destruct": ("HD { r: {M} }", "HD", False),
    "blind-glue": ("HB { r: {M}, d: D { k: 1 } }", "HB", False),
}
# Holder: (setup with {V} the value, release, caps, sees whatever the glue: a call handing the
# value on uses it, and a `with`'s `finally` is code that reads the state).
RELEASE_HOLDER = {
    "local": ("let b = {V};", "destroy b;", [], False),
    "box": ("let b = new[al] {V};", "destroy[fr] b;", ["al: Alloc", "fr: Free"], False),
    "rc": ("let b = rc[al]({V});", "destroy b;", ["al: Alloc"], False),
    "mutex": ("let b = mutex({V});", "destroy b;", [], False),
    "array": ("let b = [{V}];", "destroy b;", [], False),
    "tracked": ("let b = tracked_arena[al](); let rf = alloc_ref(b, {V});", "destroy b;",
                ["al: Alloc"], False),
    "pool": ("let b = pool[al](); let g = gen_new(b, {V});", "destroy b;", ["al: Alloc"], False),
    "callee": ("let b = {V};", "drop_t<{T}>(b);", [], True),
    "state": (None, None, [], True),
}


def release_programs():
    """(name, source, sees) for every glue kind × holder, and the `dyn` box row."""
    out = []
    for gk, (v, t, sees) in GLUE.items():
        for hk, (setup, rel, caps, always) in RELEASE_HOLDER.items():
            val = v.replace("{M}", "&mut n")
            items = list(RELEASE_ITEMS)
            if hk == "state":
                items.append(f"handler St(h: {t}) for E {{ tail get() {{ 0 }} "
                             "finally { let h = self.h; destroy h } }")
                body = [f"let v = with st = St({val}) {{ let w = &n; w }};", "*v"]
            else:
                body = [setup.replace("{V}", val), "let w = &n;", rel.replace("{T}", t), "*w"]
            out.append((f"R-{gk}-{hk}", items, caps, ["let n = 0;"] + body, sees or always))
    out.append(("R-dyn-capture", list(RELEASE_ITEMS), ["al: Alloc", "fr: Free"],
                ["let n = 0;", "let r = &n;", "let d = dyn[al] & || -> Int { *r };", "n = 5;",
                 "destroy[fr] d;", "n"], True))
    return [(name, "\n".join(items) + f"\nfn main{'[' + ', '.join(caps) + ']' if caps else ''}"
             "() -> Int {\n    " + "\n    ".join(body) + "\n}\n", sees)
            for name, items, caps, body, sees in out]


def programs():
    out = {}
    for precise in (False, True):
        for bk, hk, rk, order in itertools.product(BORROW, HOLDER, ROUTE, ORDERS):
            src = program(bk, hk, rk, order, precise)
            if src is None:
                continue
            out[f"{'P' if precise else 'S'}-{bk}-{hk}-{rk}-{order}.w"] = src
    for name, src, _sees in release_programs():
        out[f"{name}.w"] = src
    return out


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for row, text in programs().items():
        with open(os.path.join(sys.argv[2], f"loan-hunt-{row}"), "w") as f:
            f.write(text)


if __name__ == "__main__":
    main()
