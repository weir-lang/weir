#!/usr/bin/env python3
"""Route matrix of the canonical-clause hole of decision 7287 (docs/agent/rules.md 42): what a
clause of a canonical handler destroys runs code with no capability (a type argument's glue,
R-NoAmbient) that R-Canon clause 7 holds to the trait row.

Subject rules: R-BoundSupply R-Canon R-DropRow R-TypeBound

usage: routes.py --emit DIR (writes `DIR/canon-<row>.w`). `just matrices canon` checks every program and runs the
monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt); the results history lives in
spikes/r7100-canon/.

Dimensions (program name `kind-payload-action-act`):
  kind     `canon` a canonical handler for a type (`canon Poke<Int> = HP`); `tp` a generic one
           at the payload (`canon Poke<P> = HP<P>`: the declaration fixes `T`); `tpr` one whose
           declaration has a type parameter of its own (`canon<U> Poke<Wr<U>> = HP<Wr<U>>`,
           resolved at the installation); `tpf` that declaration resolved inside a generic
           function at its own `T` (`f<T: drops {…}>`, called at the payload); `plain` the
           control: a non-canonical handler of the same effect installed by `with`, performed in
           a function `within soft` (`names only {Poke, Alloc, Lg, <the trait row>} ground
           {diverge}`, the canonical extent's limit and what a perform on a capability parameter
           and the closure payload charge): R-Clause's row read through R-BoundSupply.
  payload  what the clause is handed: `own` an arena over the user backing `Bk`; `clo` a closure
           capturing the capability `l`; `dyn` a `dyn` box; `glue` a struct whose drop glue
           performs through its capability parameter (`drop[l: Lg]`).
  action   `nothing` dropped at the clause's exit; `destroy` destroyed first (a closure: called);
           `callee` handed to a callee that destroys it; `ret` returned (the installer destroys
           it); `state` (control only: a canonical handler has no fields) stored in the handler's
           state, destroyed by `finally`; `resume` (control only: a canonical op is `tail`, whose
           clause's value is its resumption, `ret`) resumed with by a `once` clause.
  act      `ext` `LgF`'s and `Bk`'s clauses call a row-less extern (`foreign`): the backing's and
           glue's row is outside every bound here (violating); `quiet` they do nothing (an
           admitted row).

The callee family (decision 7295, hole 7304; program name `cp-who-what-where`, `cp_programs`): a
generic canonical clause hands its `T` to code with a pool of its own. `who` destroys it (CP_WHO:
the clause, callees with the trait row's pool, a narrower one or an undeclared `U`, closures by
name or handed on, nested canonical ops, glue, a container a callee destroys, two callees deep);
`what` `T` is at the instance (`lk` glue needing a capability outside the trait row, `box` one
in it but outside the narrow pools, `glue` one in every pool but the empty one, `ga` glue taking
the row's `Alloc`, which a pool's `Free` does not give, `int`); `where`
the instance is fixed (`tp`, `tpr`, `tpf` as above; `plain` the control: the same clause in a
plain handler, performed under the canonical extent's bound).

The pool-identity family (decision 7366, the canon-pool landing's mutation survivors; program
name `ct-who-what-where`, `ct_programs`): which of the clause's capabilities a destroyer's pool
holds. `who` (CT_WHO): `role` a callee holding `Lg` alone where the row also has `Lk` (another
capability of the same role); `region` a callee whose pool is an allocator of a region of its
own (`Fb` over a local buffer), its `Free` serving no region the row's does; `narrowa` a callee
holding `Lg` alone where the row also has an `Alloc`; `allocf` a callee whose `drops {al}` holds
the row's `Alloc` as its `Free`; `nesta` a nested canonical installation whose row's `Free` the
clause supplies with its `Alloc`; `nesti` one whose row's `Base` the clause supplies with a
`Top` (`effect Top : Base`) beside its `Alloc`, the nested handler handing `V` to a callee
holding `Base` alone. `what`: `k` glue needing `Lk`, `g` glue needing `Lg`, `box` a `Box` (its
`Free`), `int`. `where`: `tp`, `tpr` as above.
"""
import itertools, os, re, sys

ACT = {"ext": ("let z = poke(n); ()", "let z = poke(1);"), "quiet": ("()", "")}

HEAD = """use std::buf::{{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop}};
extern "C" fn poke(a: Int) -> Int {{ a }}
effect Lg {{ tail op lg(n: Int) -> Unit; }}
handler LgF for Lg shared {{ tail lg(n: Int) {{ {act} }} }}
struct D: destruct {{ n: Int }} drop[l: Lg] {{ l.lg(self.n) }}
struct G: destruct {{ n: Int }} drop[l: Lg] {{ l.lg(self.n) }}
struct Wr<U>: destruct {{ u: U }}
handler Bk[up: Alloc] for Alloc region up {{ tail alloc(l: Layout) {{ {a} up.alloc(l) }} tail free(m: Mem[_]) {{ {a} up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}
"""

# payload: (type, setup in main, argument, teardown in main, what the clause's Δ_inst needs to
#           destroy it, by value)
PAYLOADS = {
    "own": ("Arena", "", "arena[bk]()", "", [], True),
    "clo": ("fn(Int) -> Unit", "", "|n: Int| -> Unit { l.lg(n) }", "", [], False),
    "dyn": ("Box[heap] dyn fn() -> Unit", "", "dyn[al] || -> Unit { () }", "", ["Free"], True),
    "glue": ("G", "", "G { n: 1 }", "", ["Lg"], True),
}
CAPNAME = {"Lg": "lg", "Free": "fr"}


def body(payload, action, x, generic):
    """The clause's body over received `x` (statements and an `Int` tail; `ret`: the value), or
    None where the combination does not exist."""
    t, _, _, _, _, byval = PAYLOADS[payload]
    if generic:
        return {"nothing": f"let k = 1; destroy {x}; k", "destroy": f"destroy {x}; 1",
                "callee": f"g<T>({x})", "ret": x}.get(action)
    if payload == "clo":
        return {"nothing": "0", "destroy": f"{x}(1); 0", "callee": f"g({x})"}.get(action)
    return {"nothing": f"let k = 1; destroy {x}; k", "destroy": f"destroy {x}; 1",
            "callee": f"g({x})", "ret": x, "state": "", "resume": ""}.get(action)


def program(kind, payload, action, act):
    t, setup, arg, td, needs, byval = PAYLOADS[payload]
    act_c, act_s = ACT[act]
    generic = kind in ("tp", "tpr", "tpf")
    if action in ("state", "resume") and kind != "plain":
        return None
    needs = [e for e in ("Lg", "Free") if e in needs]
    # Returned or resumed with, the payload is the installer's to destroy: a non-generic clause
    # then uses no capability (R-UnusedCap).
    main_free = "Free" in needs and action in ("ret", "resume")
    if action in ("ret", "resume") and not generic:
        needs = []
    b = body(payload, action, "x", generic)
    if b is None:
        return None
    # A canonical handler's row capabilities declare no region (R-Canon clause 11); a plain
    # handler's `Free` serves the heap the payload's storage is in. A callee declares the clause's
    # capabilities as the clause holds them: one serving the heap under a canonical clause's
    # region-less `Free` was R-Home, not the canonical route (canon-dyn-callee-quiet).
    heap = lambda e: f"{e}[heap]" if e == "Free" else e  # noqa: E731
    caps = ", ".join(f"{CAPNAME[e]}: {e if kind != 'plain' else heap(e)}" for e in needs)
    hcaps = f"[{caps}]" if caps else ""
    gcaps = hcaps
    cargs = ", ".join({"Lg": "l", "Free": "fr"}[e] for e in needs)
    row = ", ".join(needs)
    items = ""
    # The callee, of the clause's capabilities.
    if action == "callee":
        gb = "x(1); 0" if payload == "clo" else "destroy x; 0"
        if generic:
            # An undeclared `T` it destroys is destroyed by its caller's pool in turn.
            items += "fn g<T>(x: T) -> Int { destroy x; 0 }\n"
            b = "g<T>(x)"
        else:
            items += f"fn g{gcaps}(x: {t}) -> Int {{ {gb} }}\n"
            b = f"g{('[' + ', '.join(CAPNAME[e] for e in needs) + ']') if needs else ''}(x)"
    ret = action in ("ret", "resume")
    if kind == "canon":
        rt = t if ret else "Int"
        items += (f"effect Poke<Self_> {{ tail op poke(x: {t}) -> {rt} row {{ {row} }}; }}\n"
                  f"handler HP{hcaps} for Poke<Int> {{ tail poke(x: {t}) {{ {b} }} }}\n"
                  "canon Poke<Int> = HP;\n")
        call = f"with hc = canon Poke<Int>[{cargs}] {{ hc.poke({arg}) }}"
        mt = t
    elif generic:
        rt = "Self_" if ret else "Int"
        items += (f"effect Poke<Self_> {{ tail op poke(x: Self_) -> {rt} row {{ {row} }}; }}\n"
                  f"handler HP<T>{hcaps} for Poke<T> {{ tail poke(x: T) {{ {b} }} }}\n")
        if kind == "tp":
            items += f"canon Poke<{t}> = HP<{t}>;\n"
            call = f"with hc = canon Poke<{t}>[{cargs}] {{ hc.poke({arg}) }}"
            mt = t
        elif kind == "tpr":
            items += "canon<U> Poke<Wr<U>> = HP<Wr<U>>;\n"
            call = f"with hc = canon Poke<Wr<{t}>>[{cargs}] {{ hc.poke(Wr<{t}> {{ u: {arg} }}) }}"
            mt = f"Wr<{t}>"
        else:
            # Resolved inside a generic function at its own `T`, which the clause destroys there
            # (R-TypeBound clause 9): its callers hold the instance.
            items += "canon<U> Poke<Wr<U>> = HP<Wr<U>>;\n"
            fargs = ", ".join(CAPNAME[e] for e in needs)
            fd = f"<T: drops {{{fargs}}}>" if needs else "<T>"
            frt = "Wr<T>" if ret else "Int"
            items += (f"fn f{fd}{hcaps}(x: T) -> {frt} {{ with hc = canon Poke<Wr<T>>[{fargs}] "
                      f"{{ hc.poke(Wr<T> {{ u: x }}) }} }}\n")
            call = f"f<{t}>{('[' + cargs + ']') if cargs else ''}({arg})"
            mt = f"Wr<{t}>"
    else:
        rt = t if ret else "Int"
        # A perform on a capability parameter may take a frame chunk through `Alloc` (R-FrameAlloc
        # clause 1), which no run of a `tail` clause does: admitted, as the canonical extent's
        # bound admits its row capabilities.
        bound = "names only {Poke, Alloc, Lg" + "".join(f", {e}" for e in needs if e != "Lg") + "} ground {diverge}"
        items += f"limit soft = {bound};\n"
        if action == "resume":
            items += (f"effect Poke {{ once op poke(x: {t}) -> {rt}; }}\n"
                      f"handler HP{hcaps} for Poke {{ once poke(x: {t}) cont kk {{ resume kk(x) }} }}\n")
            inst = f"HP{('[' + cargs + ']') if cargs else ''}"
        elif action == "state":
            items += (f"effect Poke {{ tail op poke(x: {t}) -> Int; }}\n"
                      f"handler HP{hcaps}(mut s: Option<{t}>) for Poke {{ tail poke(x: {t}) {{ "
                      f"let o = replace(&mut self.s, Some<{t}>(x)); match o {{ Some(b) => {{ destroy b }}, None => () }}; 0 }} "
                      f"finally {{ let o = self.s; match o {{ Some(b) => {{ destroy b }}, None => () }} }} }}\n")
            inst = f"HP{('[' + cargs + ']') if cargs else ''}(None<{t}>())"
        else:
            items += (f"effect Poke {{ tail op poke(x: {t}) -> {rt}; }}\n"
                      f"handler HP{hcaps} for Poke {{ tail poke(x: {t}) {{ {b} }} }}\n")
            inst = f"HP{('[' + cargs + ']') if cargs else ''}"
        items += f"fn k[hc: Poke](x: {t}) -> {rt} within soft {{ hc.poke(x) }}\n"
        # The result and a borrowed payload are used inside the `with`: an op result or an
        # `&mut` argument of a plain handler may hold its state (R-HandOut clause 4).
        if ret:
            if payload == "clo":
                return None
            call = f"with hc = {inst} {{ {setup} let v = k[hc]({arg}); destroy v; {td} 0 }}"
        else:
            call = f"with hc = {inst} {{ {setup} let v = k[hc]({arg}); {td} v }}"
        use, setup = call, ""
    if kind == "plain":
        pass
    elif ret:
        use = f"let v = {call}; destroy v; {td} 0"
        if payload == "clo":
            return None
    else:
        use = f"let v = {call}; {td} v"
    body_m = f"{setup} {use}".strip()
    if payload == "own":
        body_m = f"with bk = Bk[al] {{ {body_m} }}"
    body_m = f"with l = LgF {{ {body_m} }}"
    mcaps = []
    if re.search(r"\bal\b", body_m):
        mcaps.append("al: Alloc")
    if re.search(r"\bfr\b", body_m) or main_free:
        mcaps.append("fr: Free")
    m = f"[{', '.join(mcaps)}]" if mcaps else ""
    return HEAD.format(act=act_c, a=act_s) + items + f"fn main{m}() -> Int {{\n    {body_m}\n}}\n"


KINDS = ["canon", "tp", "tpr", "tpf", "plain"]
ACTIONS = ["nothing", "destroy", "callee", "ret", "state", "resume"]
ACTS = ["ext", "quiet"]


def programs():
    progs = {}
    for k, p, a, x in itertools.product(KINDS, PAYLOADS, ACTIONS, ACTS):
        s = program(k, p, a, x)
        if s is not None:
            progs[f"{k}-{p}-{a}-{x}.w"] = s
    progs.update(cp_programs())
    progs.update(ct_programs())
    return progs


# The callee dimension (decision 7295, hole 7304): a generic canonical clause whose `T` is
# destroyed by code with its own pool. Program name `cp-who-what-where`. The trait row is
# {Lg, Free, Alloc}; the handler takes all three (`l`, `fr`, `al`).
CP_HEAD = """effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
effect Lk { tail op lk(n: Int) -> Unit; }
handler LkF for Lk shared { tail lk(n: Int) { () } }
struct G: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
struct K: destruct { n: Int } drop[k: Lk] { k.lk(self.n) }
struct GA: destruct { n: Int } drop[a: Alloc] { () }
struct Wr<U>: destruct { u: U }
struct Hd<U>: destruct { u: U } drop[l: Lg] { l.lg(1) }
struct Hg<U>: destruct { u: U } drop { let u = self.u; let z = g<U>(u); () }
fn g<U>(x: U) -> Int { destroy x; 0 }
fn gn<U: drops {l}>[l: Lg](x: U) -> Int { destroy x; 0 }
fn gs<U: drops {l, fr, al}>[l: Lg, fr: Free, al: Alloc](x: U) -> Int { destroy x; 0 }
fn g2<U>(x: U) -> Int { g<U>(x) }
fn g2n<U: drops {l}>[l: Lg](x: U) -> Int { gn<U>[l](x) }
fn gf<U: drops {fr}>[fr: Free](x: U) -> Int { destroy x; 0 }
fn run<U>(c: fn(U) -> Int, x: U) -> Int { c(x) }
effect Eat<Self_> { tail op eat(x: Self_) -> Int row { Lg }; }
handler HE<V>[l: Lg] for Eat<V> { tail eat(x: V) { destroy x; 0 } }
canon<V> Eat<V> = HE<V>;
"""
# who destroys `x: T` (the clause's body): `self` the clause; `same` a callee whose `drops` bound
# is the trait row; `narrow` one whose is `{l}`; `undecl` a callee generic in its own undeclared
# `U` at `T`; `clo` a closure called by name destroying it, `clog` one handing it to `g`; `cloh`
# and `clohg` the same closures handed on to `run`; `nest` a nested canonical op through `T`'s
# `canon(Eat)` bound, `nestb` through the blanket `canon<V> Eat<V>` (Eat's row is `{Lg}`); `glue`
# a struct holding it whose glue performs (its fields destroyed at the site), `glueg` one whose
# glue hands it to `g`; `opt`, `box`, `wr` an `Option<T>`, `Box T`, `Wr<T>` a callee destroys
# (`box` through `gf`'s `drops {fr}`); `deep` two callees deep, `deepn` through `gn`'s pool.
CP_WHO = {
    "self": "destroy x; 0",
    "same": "gs<T>[l, fr, al](x)",
    "narrow": "gn<T>[l](x)",
    "undecl": "g<T>(x)",
    "clo": "let c = |y: T| -> Int { destroy y; 0 }; c(x)",
    "clog": "let c = |y: T| -> Int { g<T>(y) }; c(x)",
    "cloh": "run<T>(|y: T| -> Int { destroy y; 0 }, x)",
    "clohg": "run<T>(|y: T| -> Int { g<T>(y) }, x)",
    "nest": "with c = canon Eat<T>[l] { c.eat(x) }",
    "nestb": "with c = canon Eat<T>[l] { c.eat(x) }",
    "glue": "let h = Hd<T> { u: x }; destroy h; 0",
    "glueg": "let h = Hg<T> { u: x }; destroy h; 0",
    "opt": "g<Option<T>>(Some<T>(x))",
    "box": "gf<Box[_] T>[fr](new[al] (x))",
    "wr": "g<Wr<T>>(Wr<T> { u: x })",
    "deep": "g2<T>(x)",
    "deepn": "g2n<T>[l](x)",
}
# A `Buf<T>` is no route here: `with_capacity` and `push` need a `tail` `alloc`, and a trait row's
# `Alloc` is `fallible` (decision 637). what `T` is where the instance is fixed: (type, value);
# `lk`'s glue needs `Lk`, outside the trait row; `box`'s a `Free` (in the row, outside `gn`'s
# pool); `glue`'s an `Lg` (in both); `ga`'s an `Alloc` (in the row, outside `gf`'s `{fr}`,
# whose `Free` serves the `Alloc`'s region).
CP_WHAT = {"lk": ("K", "K { n: 1 }"), "box": ("Box[heap] Int", "new[al] (1)"),
           "glue": ("G", "G { n: 1 }"), "ga": ("GA", "GA { n: 1 }"), "int": ("Int", "1")}
CP_WHERE = ["tp", "tpr", "tpf", "plain"]


def cp_program(who, what, where):
    t, arg = CP_WHAT[what]
    b = CP_WHO[who]
    bound = ": canon(Eat)" if who == "nest" else ""
    items = ""
    if where == "plain":
        # The control: the same clause in a plain handler taking the capabilities it names (its
        # `Free` and `Alloc` serving the heap), performed under the canonical extent's bound,
        # which admits what the root's row capabilities run.
        b = b.replace("[_]", "[heap]")
        used = [(n, e) for n, e in (("l", "Lg"), ("fr", "Free[heap]"), ("al", "Alloc[heap]"))
                if re.search(rf"\b{n}\b", b)]
        hcaps = f"[{', '.join(f'{n}: {e}' for n, e in used)}]" if used else ""
        cargs = f"[{', '.join(n for n, _ in used)}]" if used else ""
        items += ("limit soft = names only {Poke, Alloc, Lg, Free} ground {diverge, heap, block, halt};\n"
                  "effect Poke<Self_> { fallible op poke(x: Self_) -> Int; }\n"
                  f"handler HP<T{bound}>{hcaps} for Poke<T> {{ fallible poke(x: T) {{ {b} }} }}\n"
                  "fn k<T>[hc: Poke<T>](x: T) -> Int within soft { hc.poke(x) }\n")
        use = f"with hc = HP<{t}>{cargs} {{ k<{t}>[hc]({arg}) }}"
    else:
        items += ("effect Poke<Self_> { fallible op poke(x: Self_) -> Int row { Lg, Free, Alloc }; }\n"
                  f"handler HP<T{bound}>[l: Lg, fr: Free, al: Alloc] for Poke<T> {{ fallible poke(x: T) {{ {b} }} }}\n")
        if where == "tp":
            items += f"canon Poke<{t}> = HP<{t}>;\n"
            use = f"with hc = canon Poke<{t}>[l, fr, al] {{ hc.poke({arg}) }}"
        elif where == "tpr":
            items += "canon<V> Poke<Wr<V>> = HP<Wr<V>>;\n"
            use = f"with hc = canon Poke<Wr<{t}>>[l, fr, al] {{ hc.poke(Wr<{t}> {{ u: {arg} }}) }}"
        else:
            # `V: drops {fr}`: a `drops` bound naming `l` does not resolve against the trait row's
            # `Lg` (a `Free` is matched by its region), so `G` and `K` do not instantiate `f`.
            items += ("canon<V> Poke<Wr<V>> = HP<Wr<V>>;\n"
                      "fn f<V: drops {fr}>[l: Lg, fr: Free, al: Alloc](x: V) -> Int { "
                      "with hc = canon Poke<Wr<V>>[l, fr, al] { hc.poke(Wr<V> { u: x }) } }\n")
            use = f"f<{t}>[l, fr, al]({arg})"
    mcaps = [c for n, c in (("al", "al: Alloc"), ("fr", "fr: Free")) if re.search(rf"\b{n}\b", use)]
    return (CP_HEAD + items + f"fn main[{', '.join(mcaps)}]() -> Int {{\n"
            f"    with l = LgF {{ with k = LkF {{ {use} }} }}\n}}\n")


def cp_programs():
    return {f"cp-{w}-{x}-{p}.w": cp_program(w, x, p)
            for w, x, p in itertools.product(CP_WHO, CP_WHAT, CP_WHERE)}


# The pool-identity family (decision 7366): program name `ct-who-what-where`. A clause is
# `fallible` where its row has an `Alloc` (a trait row's `Alloc` is, decision 637), else `tail`;
# `Fb` allocates from a buffer, a region of its own.
CT_HEAD = """use std::alloc::{bump_alloc};
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
effect Lk { tail op lk(n: Int) -> Unit; }
handler LkF for Lk shared { tail lk(n: Int) { () } }
effect Base { tail op base(n: Int) -> Unit; }
effect Top : Base { }
handler TopF for Top shared { tail base(n: Int) { () } }
struct G: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
struct K: destruct { n: Int } drop[k: Lk] { k.lk(self.n) }
struct Wr<U>: destruct { u: U }
handler Fb(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } }
    tail free(q: Mem[_]) { discard q }
    tail resize(q: &mut Mem[_], l: Layout) { () }
}
fn gn<U: drops {l}>[l: Lg](x: U) -> Int { destroy x; 0 }
fn gq<U: drops {a}, q: region>[a: Alloc[q]](x: U) -> Int { destroy x; 0 }
fn ga<U: drops {al}>[al: Alloc](x: U) -> Int { destroy x; 0 }
fn gb<U: drops {b}>[b: Base](x: U) -> Int { destroy x; 0 }
effect EatA<Self_> { tail op eat(x: Self_) -> Int row { Lg, Free }; }
handler HEA<V>[l: Lg, fr: Free] for EatA<V> { tail eat(x: V) { destroy x; 0 } }
canon<V> EatA<V> = HEA<V>;
effect EatB<Self_> { fallible op eat(x: Self_) -> Int row { Base, Alloc }; }
handler HEB<V>[b: Base, al: Alloc] for EatB<V> { fallible eat(x: V) { gb<V>[b](x) } }
canon<V> EatB<V> = HEB<V>;
"""
# who: (the handler's capabilities, which are the trait row in order, the clause's body)
CT_WHO = {
    "role": ([("l", "Lg"), ("k", "Lk")], "gn<T>[l](x)"),
    "region": ([("fr", "Free")],
               "let b = array_repeat(0u8, 64); with bk = Fb(array_view_mut(&mut b), 0usize) { gq<T>[bk](x) }"),
    "narrowa": ([("l", "Lg"), ("al", "Alloc")], "gn<T>[l](x)"),
    "allocf": ([("al", "Alloc")], "ga<T>[al](x)"),
    "nesta": ([("l", "Lg"), ("al", "Alloc")], "with c = canon EatA<T>[l, al] { c.eat(x) }"),
    "nesti": ([("t", "Top"), ("al", "Alloc")], "with c = canon EatB<T>[t, al] { c.eat(x) }"),
}
CT_WHAT = {"k": ("K", "K { n: 1 }"), "g": ("G", "G { n: 1 }"),
           "box": ("Box[heap] Int", "new[al] (1)"), "int": ("Int", "1")}
CT_WHERE = ["tp", "tpr"]


def ct_program(who, what, where):
    caps, b = CT_WHO[who]
    t, arg = CT_WHAT[what]
    row = ", ".join(e for _, e in caps)
    hcaps = ", ".join(f"{n}: {e}" for n, e in caps)
    args = ", ".join(n for n, _ in caps)
    kind = "fallible" if "Alloc" in row else "tail"
    items = (f"effect Poke<Self_> {{ {kind} op poke(x: Self_) -> Int row {{ {row} }}; }}\n"
             f"handler HP<T>[{hcaps}] for Poke<T> {{ {kind} poke(x: T) {{ {b} }} }}\n")
    if where == "tp":
        items += f"canon Poke<{t}> = HP<{t}>;\n"
        use = f"with hc = canon Poke<{t}>[{args}] {{ hc.poke({arg}) }}"
    else:
        items += "canon<V> Poke<Wr<V>> = HP<Wr<V>>;\n"
        use = f"with hc = canon Poke<Wr<{t}>>[{args}] {{ hc.poke(Wr<{t}> {{ u: {arg} }}) }}"
    mcaps = [c for n, c in (("al", "al: Alloc"), ("fr", "fr: Free")) if re.search(rf"\b{n}\b", use)]
    return (CT_HEAD + items + f"fn main[{', '.join(mcaps)}]() -> Int {{\n"
            f"    with l = LgF {{ with k = LkF {{ with t = TopF {{ {use} }} }} }}\n}}\n")


def ct_programs():
    return {f"ct-{w}-{x}-{p}.w": ct_program(w, x, p)
            for w, x, p in itertools.product(CT_WHO, CT_WHAT, CT_WHERE)}


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"canon-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
