#!/usr/bin/env python3
"""EnvelopeHunt generator (round r6700): carriers of unseen code x actions x where x bound.

Each probe starts with `// route: …`.

Subject rules: R-BoundSupply R-Dyn R-Envelope R-Escape R-Held R-Loan R-Residual R-Spawn

usage: routes.py --emit DIR (writes DIR/envelope-kernel-<row>.w); `just matrices envelope-kernel` checks every program
and runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt). Results history:
spikes/envelope-kernel/hunt/.
"""
import os, sys

DECL = {
    "poke": 'extern "C" fn poke(a: Int) -> Int { a }',
    "wr": 'extern "C" fn wr(a: Int) -> Int with { io } { a }',
    "V": "struct V: destruct { x: Int }",
    "Lg": "effect Lg { tail op lg(n: Int) -> Unit; }",
    "LgF": "handler LgF for Lg shared { tail lg(n: Int) { poke(n); () } }",
    "LgL": "handler LgF for Lg shared { tail lg(n: Int) { loop { } } }",
    "LgIO": "handler LgF for Lg shared { tail lg(n: Int) { wr(n); () } }",
    "DL": "struct D: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }",
    "DF": "struct D: destruct { n: Int } drop { poke(self.n); () }",
    "DLoop": "struct D: destruct { n: Int } drop { loop { } }",
    "DIO": "struct D: destruct { n: Int } drop { wr(self.n); () }",
    "Y": "effect Y { linear op y() -> Unit; }\nhandler KS for Y shared { linear y() cont k { resume k(()) } }",
    "Fz": "effect Ez { tail op t() -> Unit; }\nhandler Fz(g: fn() -> Unit) for Ez { tail t() { () } finally { let h = self.g; h() } }",
    "Cb": "effect Cb { linear op go(f: fn() -> Unit) -> Unit; }\nhandler CbH for Cb { linear go(f: fn() -> Unit) cont k { f(); resume k(()) } }",
    "CbA": "effect Cb { linear op go(f: fn() -> Unit) -> Unit; }\nhandler CbH for Cb { linear go(f: fn() -> Unit) cont k { resume k(()); f() } }",
    "E": """effect E { once op wait() -> Unit; }
handler H[th: Threads](s: Slots[Unit, once]) for E shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    finally {
        par[th] i in 0..2 {
            if i == 1 {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else { () }
            } else { () }
        };
        slot_drop(self.s)
    }
}""",
    "UA": """handler UA[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { poke(1); up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}""",
    "Exec": """effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        loop {
            if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}""",
}
ORDER = ["poke", "wr", "V", "Lg", "LgF", "LgL", "LgIO", "DL", "DF", "DLoop", "DIO", "Y", "Fz",
         "Cb", "CbA", "E", "UA", "Exec"]

BOUNDS = {
    # the witness's bound: excludes foreign, io, diverge and the root heap's `halt`
    "S": ("soft", "limit soft = names only {Free, Lg} ground {heap, block};"),
    # admits the root Alloc's row {heap, block, halt}; excludes foreign, io, diverge
    "H": ("heapy", "limit heapy = names any ground {heap, block, halt};"),
    "RT": ("realtime", ""),
    # admits the strict cross Pool's own clause row {thread, diverge} and the root heap; excludes foreign, io
    "P": ("pool", "limit pool = names any ground {heap, block, halt, thread, diverge};"),
}

# ---------------------------------------------------------------- actions: what the unseen code does
# setup: main's body around the call, `@CALL@` the call statement.
ACTIONS = {
    "arena": dict(desc="new[a.alloc] through an arena over the root Alloc (backing in view)",
                  decls=["V"], caps=["al: Alloc"], setup="let a = arena[al]();\n    with a { @CALL@ };",
                  body="let v = new[a.alloc] V { x: 1 }; destroy v"),
    "rootalloc": dict(desc="new[al] through the captured root Alloc", decls=["V"], caps=["al: Alloc", "fr: Free"],
                      setup="@CALL@;", body="let v = new[al] V { x: 1 }; destroy v"),
    "freecap": dict(desc="destroy of a captured root Box (frees)", decls=["V"], caps=["al: Alloc", "fr: Free"],
                    setup="let v = new[al] V { x: 1 };\n    @CALL@;", body="destroy v"),
    "opF": dict(desc="l.lg(1) through a captured Lg whose clause calls an extern",
                decls=["poke", "Lg", "LgF"], caps=[], setup="with l = LgF { @CALL@ };", body="l.lg(1)"),
    "opL": dict(desc="l.lg(1) through a captured Lg whose clause loops",
                decls=["Lg", "LgL"], caps=[], setup="with l = LgF { @CALL@ };", body="l.lg(1)"),
    "opIO": dict(desc="l.lg(1) through a captured Lg whose clause does io",
                 decls=["wr", "Lg", "LgIO"], caps=[], setup="with l = LgF { @CALL@ };", body="l.lg(1)"),
    "glueF": dict(desc="destroys a local D whose glue calls an extern", decls=["poke", "DF"], caps=[],
                  setup="@CALL@;", body="let d = D { n: 1 }; destroy d"),
    "externF": dict(desc="calls an extern directly", decls=["poke"], caps=[], setup="@CALL@;",
                    body="let z = poke(1); ()"),
    "loop": dict(desc="loops", decls=[], caps=[], setup="@CALL@;", body="loop { }"),
    "writemut": dict(desc="writes through a captured &mut Int", decls=[], caps=[],
                     setup="let x = 0;\n    let p = &mut x;\n    @CALL@;", body="*p = 1"),
    "migrate": dict(desc="e.wait() on a captured strict cross executor (suspends/migrates)", decls=["E"],
                    caps=["th: Threads", "al: Alloc"],
                    setup="with e = H[th](slots[al]()) {\n        @CALL@;\n    };", body="e.wait()"),
    "driven": dict(desc="allocates through a captured driven allocator UA whose alloc clause calls an extern",
                   decls=["poke", "V", "UA"], caps=["al: Alloc"], setup="with ua = UA[al] { @CALL@ };",
                   body="let v = new[ua] V { x: 1 }; destroy v"),
}

# ---------------------------------------------------------------- where the callee runs f
# (decls, extra callee caps, body(f))
WHERE = {
    "direct": ([], [], lambda f: f"{f}()"),
    "sched": (["Y"], [], lambda f: f"with w = KS {{ w.y(); {f}() }}"),
    "finally": (["Fz"], [], lambda f: f"with z = Fz({f}) {{ z.t() }}"),
    "clause": (["Cb"], [], lambda f: f"with c = CbH {{ c.go({f}) }}"),
    "clauseafter": (["CbA"], [], lambda f: f"with c = CbH {{ c.go({f}) }}"),
}

PLACES = ["none", "env", "envinner", "with", "withincallee", "withincaller"]

probes = {}


def add(name, route, decls, bound, src):
    assert name not in probes, name
    ds = [DECL[k] for k in ORDER if k in set(decls)]
    bl = BOUNDS[bound][1] if bound else ""
    if bound == "S" and "Lg" not in decls:
        bl = bl.replace("{Free, Lg}", "{Free}")
    head = "\n".join(ds + ([bl] if bl else []))
    probes[name] = f"// route: {route}\n{head}\n{src.strip()}\n"


def capdecl(cs):
    seen = []
    for c in cs:
        if c not in seen:
            seen.append(c)
    return f"[{', '.join(seen)}]" if seen else ""


def capargs(cs):
    names = []
    for c in cs:
        n = c.split(":")[0]
        if n not in names:
            names.append(n)
    return f"[{', '.join(names)}]" if names else ""


def callee(place, B, T, body, cc):
    """callee defs and the call template (`@ARG@`) for a placement."""
    CD, CA = capdecl(cc), capargs(cc)
    env = f" within {B}"
    if place == "none":
        return f"fn run{CD}(f: {T}) -> Unit {{ {body} }}", f"run{CA}(@ARG@)"
    if place == "env":
        return f"fn run{CD}(f: {T}{env}) -> Unit {{ {body} }}", f"run{CA}(@ARG@)"
    if place == "envinner":
        return (f"fn inner{CD}(f: {T}{env}) -> Unit within {B} {{ {body} }}\n"
                f"fn run{CD}(f: {T}{env}) -> Unit {{ inner{CA}(f) }}"), f"run{CA}(@ARG@)"
    if place == "with":
        return f"fn run{CD}(f: {T}) -> Unit within {B} {{ {body} }}", f"run{CA}(@ARG@)"
    if place == "envwith":
        return f"fn run{CD}(f: {T}{env}) -> Unit within {B} {{ {body} }}", f"run{CA}(@ARG@)"
    if place == "withincallee":
        return f"fn run{CD}(f: {T}) -> Unit {{ within {B} {{ {body} }} }}", f"run{CA}(@ARG@)"
    if place == "withincaller":
        return f"fn run{CD}(f: {T}) -> Unit {{ {body} }}", f"within {B} {{ run{CA}(@ARG@) }}"
    raise KeyError(place)


def main_fn(caps, setup, stmt):
    return f"fn main{capdecl(caps)}() -> Int {{\n    {setup.replace('@CALL@', stmt)}\n    1\n}}"


def probe(grid, an, carrier, where, place, bk):
    a = ACTIONS[an]
    B = BOUNDS[bk][0]
    wd, wc, wb = WHERE[where]
    clos = f"|| -> Unit {{ {a['body']} }}"
    caps = list(a["caps"]) + list(wc)
    decls = list(a["decls"]) + list(wd)
    pre = ""
    T = "fn() -> Unit"
    if carrier == "lit":
        arg = clos
    elif carrier == "let":
        pre, arg = f"let c = {clos};\n    ", "c"
    elif carrier == "dyn":
        caps += ["al: Alloc", "fr: Free"]
        T = "&Box[_] dyn fn() -> Unit"
        pre, arg = f"let c = dyn[al] {clos};\n    ", "&c"
    else:
        raise KeyError(carrier)
    defs, call = callee(place, B, T, wb("f"), wc)
    stmt = pre + call.replace("@ARG@", arg) + (";\n    destroy c" if carrier == "dyn" else "")
    route = f"{grid}: carrier={carrier} action={an} ({a['desc']}) where={where} place={place} bound={B}"
    add(f"{grid}-{an}-{carrier}-{where}-{place}-{bk}", route, decls, bk,
        defs + "\n" + main_fn(caps, a["setup"], stmt))


# ---------------------------------------------------------------- grid A: every action x placement (literal, direct)
for an in ACTIONS:
    # a closure captures by reference: it cannot destroy what it captures (W-Move), so a literal
    # carrying `freecap` is not drawn
    if an == "freecap":
        continue
    for place in PLACES:
        probe("A", an, "lit", "direct", place, "S")
# The same-thread `Nursery` children (action `spawn`, `drivenspawn`'s clause child, where
# `child`) are retired with same-thread children (decision 13272).
for an in ["arena", "rootalloc", "migrate", "writemut"]:
    for place in ["envinner", "with", "withincaller"]:
        probe("A", an, "lit", "direct", place, "RT")

# ---------------------------------------------------------------- grid B: a let-bound closure handed on
KEY = ["arena", "opF", "glueF", "driven", "migrate"]
for an in KEY:
    for place in ["envinner", "with", "withincaller", "none"]:
        probe("B", an, "let", "direct", place, "S")

# ---------------------------------------------------------------- grid B dyn: boxed closures (portable captures, capability parameters)
DYN = {
    "opF": dict(decls=["poke", "Lg", "LgF"], setup="with l = LgF { @CALL@ };", ty="dyn fn[k: Lg]() -> Unit",
                lit="fn[k: Lg] || -> Unit { k.lg(1) }", cc="[l: Lg]", ca="[l]",
                inv="f[l]()", later="g[l]()", bound="S"),
    "driven": dict(decls=["poke", "V", "UA"], setup="with ua = UA[al] { @CALL@ };", ty="dyn fn[k: Alloc]() -> Unit",
                   lit="fn[k: Alloc] || -> Unit { let v = new[k] V { x: 1 }; destroy v }", cc="[ua: Alloc]",
                   ca="[ua]", inv="f[ua]()", later="g[ua]()", bound="H"),
    "rootalloc": dict(decls=["V"], setup="@CALL@;", ty="dyn fn[k: Alloc]() -> Unit",
                      lit="fn[k: Alloc] || -> Unit { let v = new[k] V { x: 1 }; destroy v }", cc="[a: Alloc]",
                      ca="[al]", inv="f[a]()", later="g[al]()", bound="RT"),
    "glueF": dict(decls=["poke", "DF"], setup="@CALL@;", ty="dyn fn() -> Unit",
                  lit="|| -> Unit { let d = D { n: 1 }; destroy d }", cc="", ca="",
                  inv="f()", later="g()", bound="S"),
}
for dn, d in DYN.items():
    B = BOUNDS[d["bound"]][0]
    # `driven`'s box is freed through the `with ua` it is made under: `main`'s `Free` would go
    # unused (R-UnusedCap, D-driven-dyn-later-free-H)
    mc = ["al: Alloc"] + ([] if dn == "driven" else ["fr: Free"])
    # a `dyn` type declares no envelope (parse.rs): its row is its capability parameters
    fty = f"&Box[_] {d['ty']}"
    run_sig = f"fn run{d['cc']}(f: {fty}) -> Unit"
    call = f"run{d['ca']}(&c)"
    V = {
        "with": (f"{run_sig} within {B} {{ {d['inv']} }}", call),
        "withincaller": (f"{run_sig} {{ {d['inv']} }}", f"within {B} {{ {call} }}"),
        "envinner": (f"fn inner{d['cc']}(f: {fty}) -> Unit within {B} {{ {d['inv']} }}\n"
                     f"{run_sig} {{ inner{capargs([d['cc'][1:-1]]) if d['cc'] else ''}(f) }}", call),
    }
    for vk, (defs, stmt) in V.items():
        add(f"B-{dn}-dyn-direct-{vk}-{d['bound']}", f"B: boxed dyn closure action={dn} place={vk} bound={B}",
            d["decls"], d["bound"],
            defs + "\n" + main_fn(mc, d["setup"],
                                  f"let c = dyn[al] {d['lit']};\n    {stmt};\n    destroy c"))
    if dn == "glueF":
        continue
    # ---- grid D: the box is handed to a bounded callee that returns it; called after the callee returned
    bty = f"Box[_] {d['ty']}"
    keep = f"fn keep(f: {bty}) -> {bty} within {B} {{ f }}"
    add(f"D-{dn}-dyn-later-within-{d['bound']}", f"D: boxed closure returned by a bounded callee, called later in a within, action={dn} bound={B}",
        d["decls"], d["bound"],
        keep + "\n" + main_fn(mc, d["setup"],
                              f"let c = dyn[al] {d['lit']};\n    let g = keep(c);\n    within {B} {{ {d['later']} }};\n    destroy g"))
    add(f"D-{dn}-dyn-later-free-{d['bound']}", f"D: boxed closure returned by a bounded callee, called later unbounded, action={dn} bound={B}",
        d["decls"], d["bound"],
        keep + "\n" + main_fn(mc, d["setup"],
                              f"let c = dyn[al] {d['lit']};\n    let g = keep(c);\n    {d['later']};\n    destroy g"))

# ---------------------------------------------------------------- grid C: where the callee runs it
for an in ["arena", "opF", "driven", "loop"]:
    # `finally`: a handler's state cannot hold a callable closure (W-FnValue), so it is not generated
    for where in ["sched", "clause"]:
        for place in ["envinner", "with", "withincallee"]:
            probe("C", an, "lit", where, place, "S")

# ---------------------------------------------------------------- grid E: out of view, handed to the maker
MK_RUN = {
    "envinner": "fn inner(f: fn() -> Unit within soft) -> Unit within soft { f() }\nfn run(f: fn() -> Unit within soft) -> Unit { inner(f) }",
    "with": "fn run(f: fn() -> Unit) -> Unit within soft { f() }",
    "none": "fn run(f: fn() -> Unit) -> Unit { f() }",
}
for mb in ["", " within soft"]:
    for rk, rdef in MK_RUN.items():
        mtag = "mbound" if mb else "mfree"
        # arena handed to the maker
        src = (f"{rdef}\nfn maker(a: Arena) -> Unit{mb} {{ with a {{ run(|| -> Unit {{ let v = new[a.alloc] V {{ x: 1 }}; destroy v }}) }}; destroy a }}\n"
               + main_fn(["al: Alloc"], "let a = arena[al]();\n    @CALL@;", "maker(a)"))
        add(f"E-arena-{mtag}-{rk}-S", f"E: arena handed to the maker ({mtag}), closure allocates in it; run={rk}",
            ["V"], "S", src)
        # Lg capability handed to the maker
        src = (f"{rdef}\nfn maker[l: Lg]() -> Unit{mb} {{ run(|| -> Unit {{ l.lg(1) }}) }}\n"
               + main_fn([], "with l = LgF { @CALL@ };", "maker[l]()"))
        add(f"E-opF-{mtag}-{rk}-S", f"E: Lg handed to the maker ({mtag}), closure performs lg; run={rk}",
            ["poke", "Lg", "LgF"], "S", src)
        # driven allocator handed to the maker
        src = (f"{rdef}\nfn maker[ua: Alloc]() -> Unit{mb} {{ run(|| -> Unit {{ let v = new[ua] V {{ x: 1 }}; destroy v }}) }}\n"
               + main_fn(["al: Alloc"], "with ua = UA[al] { @CALL@ };", "maker[ua]()"))
        add(f"E-driven-{mtag}-{rk}-S", f"E: driven UA handed to the maker ({mtag}), closure allocates; run={rk}",
            ["poke", "V", "UA"], "S", src)

# ---------------------------------------------------------------- grid G: drop glue of a type parameter
GLUE_T = {
    "DF": (["poke", "DF"], "D { n: 1 }", "D", "glue calls an extern"),
    "DLoop": (["DLoop"], "D { n: 1 }", "D", "glue loops"),
    "DIO": (["wr", "DIO"], "D { n: 1 }", "D", "glue does io"),
}
GLUE_P = {
    "with": ("fn rt<U>(s: U) -> Unit within soft { destroy s }", "rt<@T@>(@V@)"),
    "withincallee": ("fn rt<U>(s: U) -> Unit { within soft { destroy s } }", "rt<@T@>(@V@)"),
    "withincaller": ("fn rt<U>(s: U) -> Unit { destroy s }", "within soft { rt<@T@>(@V@) }"),
    "sched": ("effect Y { linear op y() -> Unit; }\nhandler KS for Y shared { linear y() cont k { resume k(()) } }\n"
              "fn rt<U>(s: U) -> Unit within soft { with w = KS { w.y(); destroy s } }", "rt<@T@>(@V@)"),
    # a generic callee hands the value on to a generic bounded callee
    "nested": ("fn rt2<W>(s: W) -> Unit within soft { destroy s }\nfn rt<U>(s: U) -> Unit { rt2<U>(s) }", "rt<@T@>(@V@)"),
}
for gk, (decls, val, ty, desc) in GLUE_T.items():
    for pk, (defs, call) in GLUE_P.items():
        stmt = call.replace("@T@", ty).replace("@V@", val)
        add(f"G-{gk}-{pk}", f"G: drop glue of a type parameter ({desc}) place={pk}", decls, "S",
            defs + "\n" + main_fn([], "@CALL@;", stmt))

# ---------------------------------------------------------------- grid K: a held task literal on a strict cross executor
# A `held` argument must be a closure literal (R-Held): a callback parameter cannot be handed on to it.
KT = {
    "opF": (["poke", "Lg", "LgF"], "|| -> Unit { l.lg(1) }", "with l = LgF { @CALL@ };",
            "captured Lg whose clause calls an extern"),
    "glueF": (["poke", "DF"], "|| -> Unit { let d = D { n: 1 }; destroy d }", "@CALL@;",
              "destroys a D whose glue calls an extern"),
    "driven": (["poke", "V", "UA"], "|| -> Unit { let v = new[ua] V { x: 1 }; destroy v }",
               "with ua = UA[al] { @CALL@ };", "allocates through a captured driven UA (extern)"),
    "loop": ([], "|| -> Unit { loop { } }", "@CALL@;", "loops"),
}
for kn, (decls, task, setup, desc) in KT.items():
    pool = "with ex = Pool[th](slots[al]()) { @S@ }"
    capn = {"opF": ("l: Lg", "l"), "driven": ("ua: Alloc", "ua")}.get(kn)
    rcd = "[ex: Exec" + (f", {capn[0]}" if capn else "") + "]"
    rca = "[ex" + (f", {capn[1]}" if capn else "") + "]"
    V = {
        # bounded callee hands the literal to the executor: the task runs in the Pool's finally, after it returned
        "with": (f"fn run{rcd}() -> Unit within pool {{ ex.spawn({task}) }}", pool.replace("@S@", f"run{rca}()")),
        # the whole executor, its finally included, inside a `within`
        "withincaller": (f"fn run{rcd}() -> Unit {{ ex.spawn({task}) }}",
                         "within pool { " + pool.replace("@S@", f"run{rca}()") + " }"),
        # the spawn alone inside a `within`: the task runs outside it
        "withinspawn": ("", pool.replace("@S@", f"within pool {{ ex.spawn({task}) }}")),
    }
    for vk, (defs, stmt) in V.items():
        add(f"K-{kn}-held-{vk}-P", f"K: held task literal on a strict cross executor action={kn} ({desc}) place={vk} bound=pool",
            decls + ["Exec"], "P", defs + "\n" + main_fn(["th: Threads", "al: Alloc"], setup, stmt))

# ---------------------------------------------------------------- grid X: sharper probes at the new carry-in / out-of-view test
SOFT = "limit soft = names only {Free, Lg} ground {heap, block};"
LGD = [DECL["poke"], DECL["Lg"], DECL["LgF"], DECL["DL"]]


def xrun(rk, B="soft"):
    """(defs, call(arg)) for one way the closure reaches bound code."""
    if rk == "envinner":
        return (f"fn inner(f: fn() -> Unit within {B}) -> Unit within {B} {{ f() }}\n"
                f"fn run(f: fn() -> Unit within {B}) -> Unit {{ inner(f) }}"), lambda a: f"run({a})"
    if rk == "with":
        return f"fn run(f: fn() -> Unit) -> Unit within {B} {{ f() }}", lambda a: f"run({a})"
    if rk == "withincaller":
        return f"fn run(f: fn() -> Unit) -> Unit {{ f() }}", lambda a: f"within {B} {{ run({a}) }}"
    raise KeyError(rk)


def xadd(name, route, decls, body):
    probes[name] = f"// route: X: {route}\n" + "\n".join(decls) + "\n" + body.strip() + "\n"


XR = ["envinner", "with", "withincaller"]
for rk in XR:
    defs, call = xrun(rk)
    # X10: closure destroys a value through a generic helper whose glue calls an extern
    xadd(f"X10-genericglue-{rk}", f"closure calls dropit<D> whose glue calls an extern; run={rk}",
         [DECL["poke"], DECL["DF"], "limit soft = names only {Free} ground {heap, block};"],
         f"""fn dropit<U>(u: U) -> Unit {{ destroy u }}
{defs}
fn main() -> Int {{
    {call('|| -> Unit { dropit<D>(D { n: 1 }) }')};
    1
}}""")
    # X16: names-only bound admitting `foreign` but not the effect `Lg`
    nm = "limit nm = names only {Free} ground {heap, block, foreign};"
    dn, cn = xrun(rk, B="nm")
    xadd(f"X16-names-op-{rk}", f"bound names only {{Free}} ground admits foreign; closure op through Lg; run={rk}",
         LGD + [nm],
         f"""{dn}
fn main() -> Int {{
    with l = LgF {{
        {cn('|| -> Unit { l.lg(1) }')}
    }};
    1
}}""")

# X22: a closure handed to an op (a clause's fn parameter) inside bound code; the clause runs it there
CBD = "effect Cb { linear op go(f: fn() -> Unit) -> Unit; }\nhandler CbH for Cb { linear go(f: fn() -> Unit) cont k { f(); resume k(()) } }"
CBT = "effect Cb { tail op go(f: fn() -> Unit) -> Unit; }\nhandler CbH for Cb { tail go(f: fn() -> Unit) { f() } }"
for cbn, cbd in [("lin", CBD), ("tail", CBT)]:
    for an, clos, extra, setup in [
            ("opF", "|| -> Unit { l.lg(1) }", LGD[:3], "with l = LgF { @S@ };"),
            ("glueF", "|| -> Unit { let d = D { n: 1 }; destroy d }", [DECL["poke"], DECL["DF"]], "@S@;"),
            ("loop", "|| -> Unit { loop { } }", [], "@S@;")]:
        sb = SOFT if "Lg" in "".join(extra) else SOFT.replace("{Free, Lg}", "{Free}")
        # handler installed outside, op performed inside a within block
        xadd(f"X22-op-{cbn}-{an}-within", f"closure literal handed to an op ({cbn} clause runs it) inside a within; action={an}",
             extra + [cbd, sb],
             f"fn main() -> Int {{\n    with c = CbH {{\n    {setup.replace('@S@', 'within soft { c.go(' + clos + ') }')}\n    }};\n    1\n}}")
        # op performed by a bounded function the handler is supplied to; the closure is its own literal
        if an == "opF":
            fdef = "fn run[c: Cb, l: Lg]() -> Unit within soft { c.go(|| -> Unit { l.lg(1) }) }"
            stmt = "run[c, l]()"
        else:
            fdef = f"fn run[c: Cb]() -> Unit within soft {{ c.go({clos}) }}"
            stmt = "run[c]()"
        xadd(f"X22-op-{cbn}-{an}-boundedfn", f"bounded fn hands a closure literal to an op whose ({cbn}) clause runs it; action={an}",
             extra + [cbd, sb],
             f"{fdef}\nfn main() -> Int {{\n    with c = CbH {{\n    {setup.replace('@S@', stmt)}\n    }};\n    1\n}}")
        # callback with an envelope handed on to an op by a bounded callee
        xadd(f"X22-op-{cbn}-{an}-envcallback", f"env-soft callback handed to an op inside a bounded callee; action={an}",
             extra + [cbd, sb],
             f"fn run[c: Cb](f: fn() -> Unit within soft) -> Unit within soft {{ c.go(f) }}\n"
             f"fn main() -> Int {{\n    with c = CbH {{\n    {setup.replace('@S@', 'run[c](' + clos + ')')}\n    }};\n    1\n}}")

for rk in XR:
    defs, call = xrun(rk)
    # X20: arena handed to the maker inside a struct
    xadd(f"X20-arena-struct-{rk}", f"struct holding an Arena handed to the maker, closure allocates in it; run={rk}",
         [DECL["V"], "struct HA: destruct { a: Arena }", SOFT.replace("{Free, Lg}", "{Free}")],
         f"""{defs}
fn maker(h: HA) -> Unit {{ let a = h.a; with a {{ {call('|| -> Unit { let v = new[a.alloc] V { x: 1 }; destroy v }')} }}; destroy a }}
fn main[al: Alloc]() -> Int {{
    maker(HA {{ a: arena[al]() }});
    1
}}""")


def programs():
    return {n + ".w": s for n, s in probes.items()}


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for row, s in programs().items():
        with open(os.path.join(sys.argv[2], "envelope-kernel-" + row), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
