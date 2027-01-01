#!/usr/bin/env python3
"""The carrier kernel's hunt (docs/agent/rules.md 42): carrier x holder x run point x extent x
what the carrier's code does, each program checked by the base and the tip binary and run
unchecked (`run`, `explore`) where either accepts it.

Subject rules: R-Bound R-BoundSupply R-Conform R-DropRow R-Envelope R-Residual R-TypeBound
R-Bound is the `answer` run point's own verdict: `Done`'s linear clause destroys the `with`'s
answer, so its R-DropRow assumption is checked against the body there (glue-local-answer-within-quiet).

usage: routes.py --refusals (the wrapped rows' refused combinations, by reason)
       routes.py --emit DIR (writes `DIR/carrier-<row>.w`, `.weir` for a surface row). `just matrices carrier` checks every program and runs
the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt); the results history lives in
spikes/r7100-carrier/.

Carriers: an owner over a user backing `Bk` (its `alloc`/`free` clauses do the act; arena,
tracked, pool), a value whose glue runs the act directly (`D`, also as a type argument), a
closure capturing the instance, the instance itself, a `dyn` box handed the instance, and a
`Slots` table over `Bk` (its storage and its tasks' frames come through it). Wrapped
owners (`wrap-`, round r10817's hunt): an arena, tracked arena or pool in an `Option`, behind
`&mut`, a struct field, an enum or `Option` payload, a `Buf` element, a `Mutex` payload or two of
these, reaching a `within soft` block or a callee `within soft` through handler state, a perform's
argument or a callee (an op's result handing it out of handler state is refused: `wrap_skip`). std's
`Reclaimer` (`reclaimer-`, surface): an arena over `Bk` or a `Box` freed through a user `Free`,
retired into one, then reclaimed or the reclaimer destroyed in a bounded extent.
Acts: `ext` a row-less extern (`foreign`, outside every bound here), `io` an extern declaring
`{io}` (a declared ground atom the bound excludes), `quiet` nothing (the control), and `loop`
(`loop {}`, for the termination restriction: a `terminal` clause, a halting perform).
Extents: `within` (a `within soft` block in view), `handed1`/`handed2` (the block in a helper the
carrier is handed to through one or two calls), `plain` (the run point is itself the extent: a
bounded callee, a closure under a bound or an envelope, a typed `let`, an op parameter, a halting
perform's closure argument).
"""
import itertools, os, re, sys

ACT = {"ext": "poke(n); ()", "io": "ioe(n); ()", "quiet": "()", "loop": "loop { }"}
ACT_STMT = {"ext": "poke(1);", "io": "ioe(1);", "quiet": "", "loop": "loop { };"}

BASE_HEAD = """extern "C" fn poke(a: Int) -> Int {{ a }}
extern "C" fn ioe(a: Int) -> Int with {{ io }} {{ a }}
effect Lg {{ tail op lg(n: Int) -> Unit; }}
handler LgF for Lg shared {{ tail lg(n: Int) {{ {act} }} }}
effect Lg2 {{ tail op lg2() -> Unit; }}
handler Lg2H for Lg2 shared {{ tail lg2() {{ () }} }}
struct D: destruct {{ n: Int }} drop[l: Lg] {{ l.lg(self.n) }}
struct Q: forget copy {{ x: Int }}
"""
BK = """handler Bk[up: Alloc] for Alloc region up {{ tail alloc(l: Layout) {{ {a} up.alloc(l) }} tail free(m: Mem[_]) {{ {a} up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}
"""

# Items a holder or run point may name; included where the program's text uses the name.
ITEMS = {
    "Wr": "struct Wr<T: destruct>: destruct { t: T }\n",
    "HD": "struct HD: destruct { d: D }\n",
    "idh": "fn idh<T: destruct>(x: T) -> T { x }\n",
    "Buf": "use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};\n",
}


# ---- carriers and holders: (type, statements making `v`, place to use in place or None) ----
GLUE_HOLDERS = {
    "local": ("D", "let v = D { n: 1 };", None),
    "field": ("HD", "let v = HD { d: D { n: 1 } };", None),
    "targ": ("Wr<D>", "let v = Wr<D> { t: D { n: 1 } };", None),
    "box": ("Box[_] D", "let v = new[al] D { n: 1 };", None),
    "buf": ("Buf<D>[_]", "let v = buf_with_capacity<D>[al](1usize); buf_push<D>[al](&mut v, D { n: 1 });", None),
}

OWNER_HOLDERS = {
    "arena": ("Arena", "let v = arena[bk]();", "v"),
    "tracked": ("Tracked[Q]", "let v = tracked_arena[bk]();", "v"),
    "pool": ("Pool[Q]", "let v = pool[bk]();", "v"),
    # One allocation made before the run point: its release frees through the backing.
    "arena1": ("Arena", "let v = arena[bk](); let y0 = alloc_ref(v, Q { x: 0 });", "v"),
    "tracked1": ("Tracked[Q]", "let v = tracked_arena[bk](); let y0 = alloc_ref(v, Q { x: 0 });", "v"),
    "pool1": ("Pool[Q]", "let v = pool[bk](); let y0 = gen_new(v, Q { x: 0 });", "v"),
}


def owner_alloc(ty, o):
    return f"let y = gen_new({o}, Q {{ x: 1 }}); ()" if ty.startswith("Pool") else f"let y = alloc_ref({o}, Q {{ x: 1 }}); ()"


def runpoint(carrier, rp, ty, place):
    """(items, extent body over `v`, what follows it or None for the answer route).
    The body consumes `v` unless `after` is non-empty."""
    owner = carrier == "owner"
    if carrier == "glue":
        g = "let d = D { n: 1 }; destroy d"
        clo = {"closure": ("fn gq(f: fn() -> Unit) -> Unit within soft { f() }\n", f"gq(|| -> Unit {{ {g} }})"),
               "env": ("fn ge(f: fn() -> Unit within soft) -> Unit { f() }\n", f"ge(|| -> Unit {{ {g} }})"),
               "let-env": ("", f"let f: fn() -> Unit within soft = || -> Unit {{ {g} }}; f()"),
               "op-env": ("effect Ru { tail op run(f: fn() -> Unit within soft) -> Unit; }\n"
                          "handler RuH for Ru { tail run(f: fn() -> Unit within soft) { f() } }\n",
                          f"with ru = RuH {{ ru.run(|| -> Unit {{ {g} }}) }}"),
               "halt": ("effect Hl { terminal op die(f: fn() -> Unit) -> !; }\n"
                        "handler HlH[pr: Process] for Hl { terminal die(f: fn() -> Unit) { f(); pr.abort() } }\n",
                        f"with h = HlH[pr] {{ h.die(|| -> Unit {{ {g} }}) }}")}
        if rp in clo:
            return clo[rp][0], clo[rp][1], "destroy v;"
    use = owner_alloc(ty, "v") if owner else None
    xuse = owner_alloc(ty, "*x") if owner else None
    tyx = f"&mut {ty}"
    # The place forms need a place; an owner's "use" is an allocation through it.
    need = rp in ("reclaim", "callee-mut", "closure-mut", "env-mut", "env-arg", "let-env-mut",
                  "op-env-mut", "state-clause", "halt-mut")
    if need and use is None:
        return None
    if rp == "destroy":
        return "", "destroy v", ""
    if rp == "reclaim":  # the place form: allocate through the owner
        return "", use, "destroy v;"
    if rp == "callee" and carrier == "glue":  # the glue's capability is handed to the callee
        return f"fn rt[l: Lg](x: {ty}) -> Unit within soft {{ destroy x }}\n", "rt[l](v)", ""
    if rp == "callee":
        return f"fn rt(x: {ty}) -> Unit within soft {{ destroy x }}\n", "rt(v)", ""
    if rp == "callee-mut":
        return f"fn rt(x: {tyx}) -> Unit within soft {{ {xuse} }}\n", "rt(&mut v)", "destroy v;"
    if rp == "generic":
        return "fn rt<U: destruct>(x: U) -> Unit within soft { destroy x }\n", f"rt<{ty}>(v)", ""
    if rp == "closure-mut":
        return "fn gq(f: fn() -> Unit) -> Unit within soft { f() }\n", f"gq(|| -> Unit {{ {use} }})", "destroy v;"
    if rp == "env-mut":
        return "fn ge(f: fn() -> Unit within soft) -> Unit { f() }\n", f"ge(|| -> Unit {{ {use} }})", "destroy v;"
    if rp == "env-arg":  # a callback under `within soft` handed the carrier as a value argument
        return (f"fn ga(f: fn({tyx}) -> Unit within soft, x: {tyx}) -> Unit {{ f(x) }}\n",
                f"ga(|x: {tyx}| -> Unit {{ {xuse} }}, &mut v)", "destroy v;")
    if rp == "let-env-mut":
        return "", f"let f: fn() -> Unit within soft = || -> Unit {{ {use} }}; f()", "destroy v;"
    if rp == "op-env-mut":
        return ("effect Ru { tail op run(f: fn() -> Unit within soft) -> Unit; }\n"
                "handler RuH for Ru { tail run(f: fn() -> Unit within soft) { f() } }\n",
                f"with ru = RuH {{ ru.run(|| -> Unit {{ {use} }}) }}", "destroy v;")
    if rp == "op":
        return (f"effect K {{ tail op kill(x: {ty}) -> Unit; }}\nhandler KH for K {{ tail kill(x: {ty}) {{ destroy x }} }}\n",
                "with k = KH { k.kill(v) }", "")
    if rp == "state":  # the `with`'s exit runs `finally`, which destroys the state
        return (f"effect K {{ tail op go() -> Unit; }}\nhandler KH(x: {ty}) for K {{ tail go() {{ () }} finally {{ let y = self.x; destroy y }} }}\n",
                "with k = KH(v) { k.go() }", "")
    if rp == "state-clause":  # a clause uses the state in place
        sx = owner_alloc(ty, "self.x")
        return (f"effect K {{ tail op go() -> Unit; }}\nhandler KH(mut x: {ty}) for K {{ tail go() {{ {sx} }} finally {{ let y = self.x; destroy y }} }}\n",
                "with k = KH(v) { k.go() }", "")
    if rp == "answer":
        return ("effect Qa { linear op a() -> Unit; }\n"
                "handler Done[pr: Process, al: Alloc] for Qa { linear a() cont k { let r = resume k(()); destroy r; pr.abort() } }\n",
                "with h = Done[pr, al] { h.a(); v }", None)
    if rp == "halt-mut":
        return ("effect Hl { terminal op die(f: fn() -> Unit) -> !; }\n"
                "handler HlH[pr: Process] for Hl { terminal die(f: fn() -> Unit) { f(); pr.abort() } }\n",
                f"with h = HlH[pr] {{ h.die(|| -> Unit {{ {use} }}) }}", "destroy v;")
    raise ValueError(rp)


# Run points that are themselves a restricting extent: also run with no `within` around them.
SELF_EXTENT = {"callee", "callee-mut", "generic", "closure", "closure-mut", "env", "env-mut", "env-arg",
               "let-env", "let-env-mut", "op-env", "op-env-mut", "clo-param-env", "halt", "halt-mut"}
GLUE_RP = ["destroy", "callee", "generic", "closure", "env", "let-env", "op-env", "op", "state",
           "answer", "halt"]
OWNER_RP = ["destroy", "reclaim", "callee", "callee-mut", "closure-mut", "env-mut", "env-arg",
            "let-env-mut", "op-env-mut", "op", "state", "state-clause", "halt-mut"]


def caps_of(text):
    out = []
    for name, c in (("lk", "Lock"), ("al", "Alloc"), ("pr", "Process")):
        if re.search(rf"\b{name}\b", text):
            out.append(f"{name}: {c}")
    return out


def assemble(act, items, setup, run, owner, ty=""):
    """A whole program: `main` installs `LgF`, `Lg2H` (and `Bk` over `al`), runs `setup` then `run`."""
    head = BASE_HEAD.format(act=ACT[act])
    if owner:
        head += BK.format(a=ACT_STMT[act])
    used = items + setup + run + " " + ty
    extra = ""
    for k, src in ITEMS.items():
        if re.search(rf"\b{k}\b", used):
            extra += src
    effects = set(re.findall(r"effect (\w+)", items))
    names = ["Alloc", "Free", "Lg", "Lg2"] + sorted(effects)
    if re.search(r"\blk\b", used):
        names.append("Lock")
    if re.search(r"\bpr\b", used):
        names.append("Process")
    uses = "".join(l + "\n" for l in extra.splitlines() if l.startswith("use "))
    extra = "".join(l + "\n" for l in extra.splitlines() if not l.startswith("use "))
    src = uses + extra + head + f"limit soft = names only {{{', '.join(names)}}} ground {{heap, block, halt}};\n" + items
    body = setup + "\n        " + run
    caps = caps_of(body + ("bk" if owner else ""))
    if owner and "al: Alloc" not in caps:
        caps.append("al: Alloc")
    decl = "[" + ", ".join(caps) + "]" if caps else ""
    inner = body
    if owner:
        inner = f"with bk = Bk[al] {{\n        {inner}\n        ()\n        }}"
    else:
        inner = inner + "\n        ()"
    src += (f"fn main{decl}() -> Unit {{\n"
            "    with l = LgF {\n"
            "      with l2 = Lg2H {\n"
            f"        {inner}\n"
            "      }\n"
            "    }\n"
            "}\n")
    return src


def program(carrier, holder, rp, extent, act):
    if carrier == "glue":
        ty, make, place = GLUE_HOLDERS[holder]
    else:
        ty, make, place = OWNER_HOLDERS[holder]
    owner = carrier == "owner"
    r = runpoint(carrier, rp, ty, place)
    if r is None:
        return None
    items, body, after = r
    if carrier == "glue":  # code destroying a `D` needs the glue's `Lg` (R-DropRow)
        items = items.replace("handler KH for K", "handler KH[l: Lg] for K").replace("handler KH(x", "handler KH[l: Lg](x")
        body = body.replace("KH {", "KH[l] {").replace("KH(v)", "KH[l](v)")
    if extent == "plain" and rp not in SELF_EXTENT:
        return None
    setup = make
    if after is None:  # the `with`'s value comes out
        if extent != "within":
            return None
        run = f"let x = within soft {{ {body} }};\n        destroy x;"
    elif extent == "within":
        run = f"within soft {{ {body} }};\n        {after}"
    elif extent == "plain":
        run = f"{body};\n        {after}"
    elif extent in ("handed1", "handed2"):
        # The extent sits in a helper the value is handed to: its carriers are out of view there.
        hbody = f"within soft {{ {body} }}; {after}"
        hcaps = (["l: Lg"] if carrier == "glue" else []) + caps_of(hbody)
        hdecl = "[" + ", ".join(hcaps) + "]" if hcaps else ""
        hargs = "[" + ", ".join(c.split(":")[0] for c in hcaps) + "]" if hcaps else ""
        items += f"fn h1{hdecl}(v: {ty}) -> Unit {{ {hbody} }}\n"
        if extent == "handed2":
            items += f"fn h2{hdecl}(v: {ty}) -> Unit {{ h1{hargs}(v) }}\n"
        run = f"{'h1' if extent == 'handed1' else 'h2'}{hargs}(v);"
    else:
        raise ValueError(extent)
    return assemble(act, items, setup, run, owner, ty)


# ---- carriers that are code: a closure, the instance, a `dyn` box, a `Slots` table ----
def code_program(carrier, rp, extent, act):
    """`c` runs `l.lg`: a closure literal capturing it, the instance itself, a `dyn` box handed it."""
    if carrier == "closure":
        setup, call, ty = "let c = || -> Unit { l.lg(1) };", "c()", None
    elif carrier == "instance":
        setup, call, ty = "", "l.lg(1)", None
    elif carrier == "dyn":
        setup, call, ty = "let c = dyn[al] fn[d: Lg] |n: Int| -> Unit { d.lg(n) };", "c[l](1)", "Box[_] dyn fn[d: Lg](Int) -> Unit"
    else:
        raise ValueError(carrier)
    items, body, after = "", None, ""
    if rp == "call":
        body = call
    elif rp == "callee":  # handed to a bounded callee
        if carrier == "closure":
            items, body = "fn gq(f: fn() -> Unit) -> Unit within soft { f() }\n", "gq(c)"
        elif carrier == "instance":
            items, body = "fn rt[d: Lg]() -> Unit within soft { d.lg(1) }\n", "rt[l]()"
        else:
            items, body = f"fn rt[d: Lg](f: &{ty}) -> Unit within soft {{ f[d](1) }}\n", "rt[l](&c)"
    elif rp == "env":
        items, body = "fn ge(f: fn() -> Unit within soft) -> Unit { f() }\n", f"ge(|| -> Unit {{ {call} }})"
    elif rp == "let-env":
        body = f"let f: fn() -> Unit within soft = || -> Unit {{ {call} }}; f()"
    elif rp == "op-env":
        items = ("effect Ru { tail op run(f: fn() -> Unit within soft) -> Unit; }\n"
                 "handler RuH for Ru { tail run(f: fn() -> Unit within soft) { f() } }\n")
        body = f"with ru = RuH {{ ru.run(|| -> Unit {{ {call} }}) }}"
    elif rp == "op-env-lax":  # the clause writes no envelope: the op's declared one binds
        items = ("effect Ru { tail op run(f: fn() -> Unit within soft) -> Unit; }\n"
                 "handler RuH for Ru { tail run(f: fn() -> Unit) { f() } }\n")
        body = f"with ru = RuH {{ ru.run(|| -> Unit {{ {call} }}) }}"
    elif rp == "clo-param-env":
        body = f"let g = |f: fn() -> Unit within soft| -> Unit {{ f() }}; g(|| -> Unit {{ {call} }})"
    elif rp == "cb-param-env":  # a callback whose parameter is typed `within soft`, handed a closure
        items = ("fn app(g: fn(fn() -> Unit within soft) -> Unit) -> Unit { g(|| -> Unit { () }) }\n"
                 "fn hh(g: fn(fn() -> Unit within soft) -> Unit, k: fn() -> Unit) -> Unit { g(k) }\n")
        body = f"hh(|f: fn() -> Unit within soft| -> Unit {{ f() }}, || -> Unit {{ {call} }})"
    elif rp == "dyn-param-env":
        items = ""
        body = (f"let g = dyn[al] |f: fn() -> Unit within soft| -> Unit {{ f() }}; g(|| -> Unit {{ {call} }}); destroy g")
    elif rp == "state":  # an instance whose clause runs it, installed inside the extent
        if carrier != "instance":
            return None
        items = "effect K { tail op go() -> Unit; }\nhandler KH[d: Lg] for K { tail go() { d.lg(1) } }\n"
        body = "with k = KH[l] { k.go() }"
    elif rp == "halt":
        items = ("effect Hl { terminal op die(f: fn() -> Unit) -> !; }\n"
                 "handler HlH[pr: Process] for Hl { terminal die(f: fn() -> Unit) { f(); pr.abort() } }\n")
        body = f"with h = HlH[pr] {{ h.die(|| -> Unit {{ {call} }}) }}"
    else:
        raise ValueError(rp)
    if carrier == "dyn":
        after = "destroy c;"
    self_ext = rp != "call" and rp != "state"
    if extent == "plain":
        if not self_ext:
            return None
        run = f"{body};\n        {after}"
    elif extent == "within":
        run = f"within soft {{ {body} }};\n        {after}"
    elif extent == "handed1":
        # The carrier is handed in: the closure as a callback, the instance as a capability.
        if carrier == "closure":
            pr = "pr" in body
            items += f"fn h1{'[pr: Process]' if pr else ''}(c: fn() -> Unit) -> Unit {{ within soft {{ {body} }} }}\n"
            run = f"h1{'[pr]' if pr else ''}(c);"
        elif carrier == "instance":
            hb = body.replace("l.lg", "l.lg").replace("[l]", "[l]")
            items += f"fn h1[l: Lg{', pr: Process' if 'pr' in hb else ''}]() -> Unit {{ within soft {{ {hb} }} }}\n"
            run = f"h1[l{', pr' if 'pr' in hb else ''}]();"
        else:
            hcaps = [c for c in caps_of(body) if not c.startswith("al")]
            hb = body
            items += f"fn h1[l: Lg{''.join(', ' + c for c in hcaps)}{', al: Alloc' if 'al' in body else ''}](c: {ty}) -> Unit {{ within soft {{ {hb} }}; destroy c }}\n"
            run = f"h1[l{''.join(', ' + c.split(':')[0] for c in hcaps)}{', al' if 'al' in body else ''}](c);"
    else:
        raise ValueError(extent)
    return assemble(act, items, setup, run, False)


CODE_RP = ["call", "callee", "env", "let-env", "op-env", "op-env-lax", "state", "halt"]


# ---- envelope sites a closure may meet (`fn(…) env B` written there), for reachability ----
# Not drawn: a `fn` result, a closure's, callback's or `dyn` box's `fn` parameter and an enum
# payload binder called as a `fn` (`call-result`, `closure-param`, `callback-param`, `dyn-param`,
# `match-binder`): W-FnValue closes each site whatever the closure does, so no row reaches one.
ENV_SITES = {
    "struct-field": ("struct SF: forget { f: fn() -> Unit within soft }\n", "let s = SF { f: || -> Unit { l.lg(1) } }; ()"),
    "extern-param": ('extern "C" fn xp(f: fn() -> Unit within soft) -> Unit { () }\n', "xp(|| -> Unit { l.lg(1) })"),
}


def env_site_program(site, act):
    items, run = ENV_SITES[site]
    return assemble(act, items, "", run + ";", False)


# ---- a `Slots` table over `Bk`: the table's storage and its tasks' frames come through it, so
# `ex.spawn` runs `Bk`'s `alloc` clause (R-FrameAlloc clause 1; `slots-within-ext` fires
# `effect-row` unchecked) ----
SLOTS_HEAD = """effect Exec {{ tail op spawn(f: held fn() -> Unit) -> Unit; }}
handler Drain(s: Slots[Unit, once]) for Exec shared strict cross {{
    tail spawn(f: fn() -> Unit) {{ slot_push_ready(self.s, task(f)) }}
    finally {{
        loop {{ if slot_next(self.s) {{ let k = slot_take(self.s); resume k(()); slot_done(self.s) }} else {{ break }} }};
        slot_drop(self.s)
    }}
}}
"""


def slots_program(extent, act):
    items = SLOTS_HEAD.format()
    if extent == "within":
        run = "with ex = Drain(slots[bk]()) { within soft { ex.spawn(|| -> Unit { () }) } };"
    elif extent == "plain":
        items += "fn rt[ex: Exec portable migrates cross]() -> Unit within soft { ex.spawn(|| -> Unit { () }) }\n"
        run = "with ex = Drain(slots[bk]()) { rt[ex]() };"
    else:
        items += "fn gq(f: fn() -> Unit) -> Unit within soft { f() }\n"
        run = "with ex = Drain(slots[bk]()) { gq(|| -> Unit { ex.spawn(|| -> Unit { () }) }) };"
    src = assemble(act, items, "", run, True)
    return src.replace("ground {heap, block, halt}", "ground {heap, block, halt, diverge}")


# ---- the `terminal` family: the carrier made or handed inside a `terminal` clause ----
TERM_HEAD = """effect Lp { tail op lp(n: Int) -> Unit; }
handler LpF for Lp shared { tail lp(n: Int) { loop { } } }
struct D: destruct { n: Int } drop[l: Lp] { l.lp(self.n) }
struct HD: destruct { d: D }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { loop { }; up.alloc(l) } tail free(m: Mem[_]) { loop { }; up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Die { terminal op die() -> !; }
"""
TERM = {
    "glue": ("D", "let v = D { n: 1 };", None),
    "glue-field": ("HD", "let v = HD { d: D { n: 1 } };", None),
    "arena-bk": ("Arena", "let v = arena[bk]();", "OWNER"),
    "pool-bk": ("Pool[Q]", "let v = pool[bk]();", "OWNER"),
}
TERM_RP = ["destroy", "reclaim", "helper", "helper-mut", "closure", "state", "op-arg"]


def term_program(holder, rp):
    ty, make, place = TERM[holder]
    owner = place == "OWNER"
    use = (lambda o: owner_alloc(ty, o)) if owner else None
    items, run, hand = "", "", ""
    if rp == "destroy":
        run = "destroy v;"
    elif rp == "reclaim":
        if use is None:
            return None
        run = f"{use('v')}; destroy v;"
    elif rp == "helper":
        items = f"fn hp(x: {ty}) -> Unit {{ destroy x }}\n"
        run = "hp(v);"
    elif rp == "helper-mut":
        if use is None:
            return None
        items = f"fn hp(x: {ty}) -> Unit {{ {use('x')} }}\n"
        run = "hp(v); destroy v;"
    elif rp == "closure":
        run = "let c = || -> Unit { destroy v }; c();"
    elif rp == "state":
        items = f"effect K {{ tail op go() -> Unit; }}\nhandler KH(x: {ty}) for K {{ tail go() {{ () }} finally {{ let y = self.x; destroy y }} }}\n"
        run = "with k = KH(v) { k.go() };"
    elif rp == "op-arg":  # handed to the clause as an op argument, made outside it
        hand = ty
        run = "destroy v;"
    caps = ["pr: Process"]
    needs_al = re.search(r"\bal\b|\bbk\b", make) is not None
    if needs_al:
        caps.append("al: Alloc")
    die_decl = f"die(v: {hand})" if hand else "die()"
    head = TERM_HEAD.replace("terminal op die() -> !", f"terminal op {die_decl} -> !")
    inner = ""
    if not hand:
        if owner:
            inner += "        with bk = Bk[al] {\n"
        inner += f"        {make}\n        {run}\n"
        if owner:
            inner += "        ()\n        };\n"
    else:
        inner += f"        {run}\n"
    uses_l = holder.startswith("glue")
    hcaps = ", ".join(caps + ([] if hand or not uses_l else ["l: Lp"]))
    if hand:
        hcaps = "pr: Process"
    src = head + items + f"handler Fail[{hcaps}] for Die {{\n    terminal {die_decl} {{\n{inner}        pr.abort()\n    }}\n}}\n"
    margs = ", ".join(c.split(":")[0] for c in caps)
    if hand:
        margs = "pr"
        body = f"{make} with f = Fail[{margs}] {{ f.die(v) }}"
        if owner:
            body = f"with bk = Bk[al] {{ {body} }}"
    else:
        body = f"with f = Fail[{margs}{', l' if uses_l else ''}] {{ f.die() }}"
    src += f"fn main[{', '.join(caps)}]() -> Unit {{ with l = LpF {{ {body} }} }}\n"
    return src


# ---- shapes no carrier rule models: a continuation ----
TOP_HEAD = """extern "C" fn poke(a: Int) -> Int { a }
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { poke(n); () } }
struct D: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
"""
TOP = {
    # `cancel` in a `within` runs the cancelled body's guard, D's glue: code above the
    # continuation, charged where it is written (R-Clause; core.md §8.22 "Not code above").
    "cont-cancel-guard": TOP_HEAD + """limit soft = names only {Free, Lg, Qa} ground {heap, block, halt};
effect Qa { once op a() -> Unit; }
handler Cn for Qa { once a() cont k { within soft { cancel k }; 0 } }
fn main() -> Int {
    with l = LgF {
        let x = with h = Cn { let d = D { n: 2 }; h.a() on_abort { destroy d }; destroy d; 1 };
        x
    }
}
""",
    # `resume` in a `within` runs the rest of the `with` body: the same.
    "cont-resume-body": TOP_HEAD + """limit soft = names only {Qa} ground {heap, block, halt};
effect Qa { once op a() -> Unit; }
handler Cn for Qa { once a() cont k { within soft { resume k(()) } } }
fn main() -> Int { with h = Cn { h.a(); poke(1) } }
""",
}


# ---- wrapped owners (round r10817's hunt, spikes/r10817-carrierhunt/): the owner reached through
# wrappers, by a route that hands it to handler state, an op's result, a perform or a callee ----
# Not drawn: an owned struct (`Ow { a: Arena, … }`) in an `Option` (`Option<Ow>` homes it in the
# caller's region, W-Type) and an `Rc` or `Arc` payload holding an owner (R-RegionRef); the hunt
# draws both where the language spells them.
WRAP_CARRIERS = {
    # name: (type, statement making `c` over `bk`, allocation through the owner place `o`)
    "arena": ("Arena", "let c = arena[bk]();", lambda o: f"let y = alloc_ref({o}, Q {{ x: 1 }});"),
    "tracked": ("Tracked[Q]", "let c = tracked_arena[bk]();", lambda o: f"let y = alloc_ref({o}, Q {{ x: 1 }});"),
    "pool": ("Pool[Q]", "let c = pool[bk]();", lambda o: f"let y = gen_new({o}, Q {{ x: 1 }});"),
}
WRAP_TYPES = {
    "Wf<": "struct Wf<T>: destruct { c: T }",
    "We<": "enum We<T>: destruct { A(T), B }",
}
WRAP_USE = "use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut_checked as buf_mut_checked};\n"


def wrap_ty(w, inner):
    return {"refmut": f"&mut {inner}", "field": f"Wf<{inner}>", "enum": f"We<{inner}>", "opt": f"Option<{inner}>",
            "buf": f"Buf<{inner}>[_]", "mutex": f"Mutex[{inner}]"}[w]


def wrap_make(w, inner, v, n):
    """(statements, value) wrapping the value `v` of type `inner`; a borrow binds `v` to `r<n>`."""
    if w == "refmut":
        return f"let r{n} = {v}; ", f"&mut r{n}"
    if w == "buf":
        return f"let b{n} = buf_with_capacity<{inner}>[al](1usize); buf_push<{inner}>[al](&mut b{n}, {v}); ", f"b{n}"
    return "", {"field": f"Wf<{inner}> {{ c: {v} }}", "enum": f"A<{inner}>({v})", "opt": f"Some<{inner}>({v})",
                "mutex": f"mutex<{inner}>({v})"}[w]


def wrap_reach(w, inner, p, n, k):
    """Code reaching the `inner` value the wrapper behind `p: &mut _` holds, as an `&mut`, then `k`."""
    q = f"p{n}"
    if w == "refmut":
        return f"{{ let {q} = &mut **{p}; {k(q)} }}"
    if w == "field":
        return f"{{ let {q} = &mut (*{p}).c; {k(q)} }}"
    if w in ("enum", "opt"):
        a, b = ("A", "B") if w == "enum" else ("Some", "None")
        return f"match &mut *{p} {{ {a}({q}) => {{ {k(q)} }}, {b} => () }}"
    if w == "buf":
        return f"{{ let {q} = buf_mut_checked<{inner}>[pa]({p}, 0usize); {k(q)} }}"
    if w == "mutex":
        return f"lk.with_lock(&*{p}, |{q}: &mut {inner}| -> Unit {{ {k(q)} }})"
    raise ValueError(w)


def wrap_caps(text):
    return [f"{n}: {e}" for n, e in (("lk", "Lock"), ("pa", "Panic"), ("al", "Alloc")) if re.search(rf"\b{n}\b", text)]


def wrap_program(carrier, chain, route, act):
    """`chain` (outermost first) holds `Option<T>` for the carrier `T`; the code under test takes the
    owner out through it, allocates through it and destroys it, inside a `within soft` block
    (`within`, `state`, `statein`, `fin`, `oplent`, `oparg`, `one`, `two`) or a callee bounded by
    `soft` (`callee`, `cl1`, `cl2`). `state` hands the instance into the block; `statein` and
    `fin` install it inside (a clause and a `finally` judged at the `with`); `oplent` takes it from
    an op's result; `oparg` hands it to a clause as a perform's argument; `one`/`two` hand
    `mk[g, gg]` two op capabilities naming one instance or two (decision 9720), `mk` using `gg`'s;
    `cl1`/`cl2` the same with a handler `K2[g, gg]`'s clause judged at its `with` (decision 9750)."""
    T, make, alloc = WRAP_CARRIERS[carrier]
    tys = [f"Option<{T}>"]
    for w in reversed(chain):
        tys.append(wrap_ty(w, tys[-1]))
    tys.reverse()
    H = tys[0]

    def site(p):
        def go(i, q):
            if i == len(chain):
                return f"match replace(&mut *{q}, None<{T}>()) {{ Some(e) => {{ {alloc('e')} destroy e }}, None => () }}"
            return wrap_reach(chain[i], tys[i + 1], q, i + 1, lambda q2: go(i + 1, q2))
        return go(0, p)

    def holder(bkname, suffix):
        """(statements, value, statements destroying the locals its borrows lend)."""
        stmts = make.replace("bk", bkname).replace("let c =", f"let c{suffix} =")
        v, refs = f"Some<{T}>(c{suffix})", []
        for i in range(len(chain) - 1, -1, -1):
            s, v = wrap_make(chain[i], tys[i + 1], v, f"{suffix}{i}")
            stmts += s
            if chain[i] == "refmut":
                refs.append(f"destroy r{suffix}{i};")
        return stmts, v, " ".join(reversed(refs))

    destroy = "destroy[al]" if "Buf<" in H else "destroy"
    items = []
    stmts, hv, refs = holder("bk", "")
    run = f"let h = {hv}; "
    after = f"{destroy} h;"
    if route == "within":
        run += f"within soft {{ let p = &mut h; {site('p')} }};"
    elif route == "callee":
        items.append(f"fn rt[{', '.join(wrap_caps(site('p')))}](p: &mut {H}) -> Unit within soft {{ {site('p')} }}"
                     .replace("rt[]", "rt"))
        cs = ", ".join(c.split(":")[0] for c in wrap_caps(site("p")))
        run += f"rt{'[' + cs + ']' if cs else ''}(&mut h);"
    elif route in ("state", "statein", "fin"):
        items.append("effect K { tail op go() -> Unit; }")
        if route == "fin":
            cl = f"tail go() {{ () }} finally {{ let p = &mut self.sh; {site('p')}; let x = self.sh; {destroy} x }}"
        else:
            cl = f"tail go() {{ let p = &mut self.sh; {site('p')} }} finally {{ let x = self.sh; {destroy} x }}"
        hc = wrap_caps(cl)
        hn = "KS" + (f"[{', '.join(c.split(':')[0] for c in hc)}]" if hc else "")
        items.append(f"handler KS{'[' + ', '.join(hc) + ']' if hc else ''}(mut sh: {H}) for K {{ {cl} }}")
        run += (f"with k = {hn}(h) {{ within soft {{ k.go() }} }};" if route == "state"
                else f"within soft {{ with k = {hn}(h) {{ k.go() }} }};")
        after = ""
    elif route in ("oplent", "one", "two", "cl1", "cl2"):
        res = {"Arena": "Arena[_]"}.get(H, H)
        items.append(f"effect Gb {{ tail op get() -> &mut {res}; tail op nop() -> Unit; }}")
        fin = f"finally {{ let x = self.sh; {destroy} x }}"
        hc = wrap_caps(fin)
        hn = "HB" + (f"[{', '.join(c.split(':')[0] for c in hc)}]" if hc else "")
        items.append(f"handler HB{'[' + ', '.join(hc) + ']' if hc else ''}(mut sh: {H}) for Gb {{ tail get() {{ &mut self.sh }} tail nop() {{ () }} {fin} }}")
        after = ""
        if route == "oplent":
            run += f"with g = {hn}(h) {{ within soft {{ let p = g.get(); {site('p')} }} }};"
        else:
            s2, hv2, refs2 = holder("bkc", "2")
            run = f"{s2}let h2 = {hv2}; " + run
            refs = f"{refs} {refs2}"
            pair = "g, g" if route in ("one", "cl1") else "g2, g"
            body = f"let p = gg.get(); {site('p')}"
            cs = wrap_caps(body)
            if route in ("one", "two"):
                items.append(f"fn mk[g: Gb, gg: Gb{''.join(', ' + c for c in cs)}]() -> Unit {{ within soft {{ {body} }}; g.nop() }}")
                call = f"mk[{pair}{''.join(', ' + c.split(':')[0] for c in cs)}]()"
            else:
                items.append("effect K { tail op go() -> Unit; }")
                items.append(f"handler K2[g: Gb, gg: Gb{''.join(', ' + c for c in cs)}] for K {{ tail go() {{ g.nop(); {body} }} }}")
                items.append("fn rtc[k: K]() -> Unit within soft { k.go() }")
                call = f"with k = K2[{pair}{''.join(', ' + c.split(':')[0] for c in cs)}] {{ rtc[k]() }}"
            run += f"with g = {hn}(h) {{ with g2 = {hn}(h2) {{ {call} }} }};"
    elif route == "oparg":
        cs = wrap_caps(site("p"))
        items.append(f"effect Kx {{ tail op kill(p: &mut {H}) -> Unit; }}")
        items.append(f"handler KxH{'[' + ', '.join(cs) + ']' if cs else ''} for Kx {{ tail kill(p: &mut {H}) {{ {site('p')} }} }}")
        kx = "KxH" + (f"[{', '.join(c.split(':')[0] for c in cs)}]" if cs else "")
        run += f"with k = {kx} {{ within soft {{ k.kill(&mut h) }} }};"
    else:
        raise ValueError(route)
    text = "\n".join(items) + stmts + run + after
    effects = re.findall(r"^effect (\w+)", "\n".join(items), re.M)
    names = ["Alloc", "Free"] + (["Lock"] if "lk." in text else []) + (["Panic"] if "[pa]" in text else []) + effects
    head = (WRAP_USE if "buf_" in text else "") + 'extern "C" fn poke(a: Int) -> Int { a }\nstruct Q: forget copy { x: Int }\n'
    head += BK.format(a=ACT_STMT[act])
    if "bkc" in text:
        head += BK.format(a="").replace("handler Bk[", "handler BkC[")
    for k, d in WRAP_TYPES.items():
        if k in text:
            head += d + "\n"
    head += f"limit soft = names only {{{', '.join(names)}}} ground {{heap, block, halt}};\n"
    inner = f"with bk = Bk[al] {{ {stmts}{run} {after} {refs} 1 }}"
    if "bkc" in text:
        inner = f"with bkc = BkC[al] {{ {inner} }}"
    caps = ", ".join(["al: Alloc"] + [c for c in wrap_caps(stmts + run + after) if not c.startswith("al")])
    return head + "\n".join(items) + ("\n" if items else "") + f"fn main[{caps}]() -> Int {{ {inner} }}\n"


WRAP_CHAINS = [[], ["refmut"], ["field"], ["enum"], ["opt"], ["buf"], ["mutex"],
               ["refmut", "field"], ["field", "refmut"], ["refmut", "refmut"], ["mutex", "refmut"]]
WRAP_ROUTES = ["within", "callee", "state", "statein", "fin", "oplent", "oparg", "one", "two", "cl1", "cl2"]


# The routes taking the owner out of an op's handler state (`oplent`, `one`, `two`, `cl1`, `cl2`).
OP_STATE_ROUTES = ("oplent", "one", "two", "cl1", "cl2")


def wrap_skip(carrier, chain, route):
    """The reason the matrix cannot hold a wrapped row, or None (`--refusals` counts them).
    `op-owner`: an op cannot hand an owner out of its handler's state: lent, R-HandOut clause 8;
    lent inward, a callback cannot move it out through its `&mut` parameter (W-ClosureBorrow
    clause 5); by value, R-HandOut ("its result holds no borrow of a type the handler's fields
    hold"), so `HB`'s routes below are written by no program. `cl1-mutex-refmut`: `cl1` over
    `Mutex[&mut _]`, whose quiet row is refused by R-Loan alone (`K2[g, g]` hands one instance
    twice where its state lends an `&mut`, decision 9720), outside this matrix's rules. Handler
    state holding the owner below the field's outermost borrow (`&mut &mut`, `Wf<&mut _>`,
    `Mutex[&mut _]`), parked in round r10817's hunt (decision 10850), is drawn since decision
    10900."""
    if route in OP_STATE_ROUTES:
        return ("op-owner: an op cannot hand an owner out of its handler's state: R-HandOut clause 8, "
                "and clause 5 by value")
    if route == "cl1" and chain == ["mutex", "refmut"]:
        return "cl1-mutex-refmut: its quiet row is R-Loan's alone (decision 9720)"
    return None


# ---- std's `Reclaimer` (surface, round r10817's hunt): an arena over `Bk` that has allocated, or a
# `Box<N>` freed through a user `Free`, retired into a `Reclaimer`, then reclaimed or destroyed in
# a `within soft` block (`within`), a callee `within soft` or `within realtime` (`fn`, `rt`), or a helper
# whose `within` is out of view, bounded itself (`mkb`) or not (`mk`). The holder: the reclaimer
# (`none`), `&mut` and `&mut &mut` of it, a field holding it (`field`), `Some` of it (`opt`). ----
RECL_BK = ("handler Bk for Alloc in up with up: Alloc {{\n    tail fn alloc(l: Layout) {{ {a} up.alloc(l) }} "
           "fn free(p: Mem) {{ {a} up.free(p) }} fn resize(p: &mut Mem, l: Layout) {{ up.resize(p, l) }}\n}}")
RECL_FREE = "handler MyFree for Free in up with up: Free {{\n    fn free(p: Mem) {{ {a} up.free(p) }}\n}}"


def reclaimer_program(kind, wrap, extent, act, backing):
    """`.weir` source, or None for a row the language cannot spell: an `Option` holder reclaimed
    through a borrow (`if let Some(x) = &mut h`: S-Type where `h` is a parameter, R-Escape in a
    `within` block); a `Reclaimer<Arena>` handed as `&mut &mut` to a callee whose limit admits the
    act, then destroyed (R-Escape clause 4 alone, decision 12631: the callee may have stored a
    loan of `*h` into `**h`, an `Arena` holding anything)."""
    T = "Arena" if kind == "arena" else "Box<N>"
    R = f"Reclaimer<{T}>"
    items = []
    if kind == "arena":
        make = (f"let rc: {R} = Reclaimer::new(2);\n        let a = arena();\n"
                "        with a { let y = Box::new(N { k: 1 }); destroy y }\n        if let Some(v) = rc.retire(a) { destroy v }\n")
    else:
        make = f"let rc: {R} = Reclaimer::new(2);\n        if let Some(v) = rc.retire(Box::new(N {{ k: 1 }})) {{ destroy v }}\n"
    hold, H, acc, owned = {
        "none": ("let h = rc;", R, "h", True),
        "refmut": ("let h = &mut rc;", f"&mut {R}", "(*h)", False),
        "refmut2": ("let r = &mut rc;\n        let h = &mut r;", f"&mut &mut {R}", "(**h)", False),
        "field": ("let h = W { r: rc };", "W", "h.r", True),
        "opt": ("let h = Some(rc);", f"Option<{R}>", None, True),
    }[wrap]
    if wrap == "field":
        items.append(f"struct W {{\n    r: {R},\n}}")
    if act == "reclaim":
        if acc is None:
            return None
        code = f"{acc}.reclaim()"
        pty, arg, post = (f"&mut {H}", "&mut h", "destroy h;") if owned else (H, "h", "destroy rc;")
    else:
        if not owned:
            return None
        code, pty, arg, post = "destroy h", H, "h", ""
    if (kind, wrap, backing) == ("arena", "refmut2", "quiet") and extent in ("fn", "mkb"):
        return None
    if extent == "within":
        run = f"within soft {{ {code} }}"
    elif extent in ("fn", "rt"):
        items.append(f"fn rt(h: {pty}) within {'soft' if extent == 'fn' else 'realtime'} with Free {{\n    {code}\n}}")
        run = f"rt({arg})"
    else:
        items.append(f"fn mk(h: {pty}){' within soft with Free' if extent == 'mkb' else ' with Free'} {{\n    within soft {{ {code} }}\n}}")
        run = f"mk({arg})"
    a = ACT_STMT[backing]
    handler = (RECL_BK if kind == "arena" else RECL_FREE).format(a=a)
    install = "with bk = Bk" if kind == "arena" else "with f = MyFree"
    body = f"    {install} {{\n        {make}        {hold}\n        {run};\n        {post}\n        1\n    }}"
    return "\n\n".join(["use std::retire::{Reclaimer};", 'extern "C" fn poke(a: Int) -> Int {\n    a\n}',
                        "struct N {\n    k: Int,\n}", handler, "limit soft = names only {Alloc, Free} ground {heap, block, halt, diverge};"]
                       + items + [f"fn main() -> Int with Alloc{', fr: Free' if kind == 'box' else ''} {{\n{body}\n}}"]) + "\n"


def programs():
    progs = {}
    for h, rp, ext, act in itertools.product(GLUE_HOLDERS, GLUE_RP, ["within", "handed1", "plain"], ["ext", "quiet"]):
        src = program("glue", h, rp, ext, act)
        if src:
            progs[f"glue-{h}-{rp}-{ext}-{act}.w"] = src
    for h, rp, ext, act in itertools.product(OWNER_HOLDERS, OWNER_RP, ["within", "handed1", "handed2", "plain"],
                                             ["ext", "quiet"]):
        src = program("owner", h, rp, ext, act)
        if src:
            progs[f"owner-{h}-{rp}-{ext}-{act}.w"] = src
    for c, rp, ext, act in itertools.product(["closure", "instance", "dyn"], CODE_RP, ["within", "handed1", "plain"],
                                             ["ext", "io", "quiet"]):
        src = code_program(c, rp, ext, act)
        if src:
            progs[f"code-{c}-{rp}-{ext}-{act}.w"] = src
    for rp in ["halt-mut"]:  # the termination restriction: the act loops
        for h in ["arena", "pool"]:
            src = program("owner", h, rp, "plain", "loop")
            if src:
                progs[f"owner-{h}-{rp}-plain-loop.w"] = src
    for h in GLUE_HOLDERS:
        progs[f"glue-{h}-halt-plain-loop.w"] = program("glue", h, "halt", "plain", "loop")
    for c in ["closure", "instance"]:
        progs[f"code-{c}-halt-plain-loop.w"] = code_program(c, "halt", "plain", "loop")
    for site, act in itertools.product(ENV_SITES, ["ext", "quiet"]):
        progs[f"envsite-{site}-{act}.w"] = env_site_program(site, act)
    for ext, act in itertools.product(["within", "plain", "closure"], ["ext", "quiet"]):
        progs[f"slots-{ext}-{act}.w"] = slots_program(ext, act)
    for n, src in TOP.items():
        progs[f"top-{n}.w"] = src
    for h, rp in itertools.product(TERM, TERM_RP):
        src = term_program(h, rp)
        if src:
            progs[f"terminal-{h}-{rp}.w"] = src
    for c, chain, route, act in itertools.product(WRAP_CARRIERS, WRAP_CHAINS, WRAP_ROUTES, ["ext", "quiet"]):
        if wrap_skip(c, chain, route) is None:
            progs[f"wrap-{c}-{'.'.join(chain) or 'none'}-{route}-{act}.w"] = wrap_program(c, chain, route, act)
    for kind, wrap, ext, act, back in itertools.product(["arena", "box"], ["none", "refmut", "refmut2", "field", "opt"],
                                                         ["within", "fn", "rt", "mk", "mkb"], ["reclaim", "drop"], ["ext", "quiet"]):
        src = reclaimer_program(kind, wrap, ext, act, back)
        if src:
            progs[f"reclaimer-{kind}-{wrap}-{ext}-{act}-{back}.weir"] = src
    return progs


def refusals():
    """`(total, Counter)` of the wrapped rows' combinations by the reason refusing each."""
    total, out = 0, {}
    for c, chain, route, act in itertools.product(WRAP_CARRIERS, WRAP_CHAINS, WRAP_ROUTES, ["ext", "quiet"]):
        total += 1
        why = wrap_skip(c, chain, route)
        if why:
            key = why.split(":")[0]
            out[key] = out.get(key, 0) + 1
    return total, out


def main():
    if len(sys.argv) == 2 and sys.argv[1] == "--refusals":
        total, out = refusals()
        print(f"wrap: {total} combinations, {sum(out.values())} refused")
        for k, n in sorted(out.items(), key=lambda kv: -kv[1]):
            print(f"  {k} {n}")
        return
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR | --refusals")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"carrier-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
