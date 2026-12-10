#!/usr/bin/env python3
"""Routes of decision 7249 (docs/agent/rules.md 42): a `fn` value called on a value whose carriers
an envelope or bound must hold, by `with_lock` on a mutex's payload or by a call by name.

Subject rules: R-BoundSupply R-Envelope R-NoReentry R-Residual

usage: routes.py --emit DIR (writes DIR/carrier-lock-<row>.w); `just matrices carrier-lock` checks every program and
runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt). Results history:
spikes/r7100-carrier/lock/.

Dimensions (program name `cb-payload-action-where-view-call-act`):
  cb      what the callback is: `penv` a callback parameter typed `within soft`; `pfnb` one with no
          envelope (bounded by its function's bound where it has one); `lit` a closure literal;
          `let` a closure bound by an untyped `let`; `letenv` one bound by a `let` typed
          `fn(...) within soft`; `op` no `fn` value: a perform hands the value to a clause that
          runs the action (decision 7258's owner-predicate site, `direct` only).
  payload what the value holds: `arena`/`pool`/`tracked` an owner over the user backing `Bk`;
          `none` an `Int`, which runs no code.
  action  what the callback does with its `&mut` parameter: `use` allocate through the owner;
          `helper` hand it to an unbounded callee that does; `nothing`.
  where   where the call is written: `unb` an unbounded function (the callback's own envelope
          the only limit); `within` a `within soft` block; `fnb` a function `within soft`;
          `clause` a clause, the callback an op parameter typed `within soft` (`penv`) or written
          there.
  view    `inview` the payload and its handlers made where the call is; `handed` handed in.
  act     what `LgF`'s clause and `Bk`'s clauses do: `ext` a row-less extern (`foreign`, which
          `soft` excludes); `quiet` nothing (the control).

Rows not drawn, since the language cannot spell them (every one rejected, its `quiet` control
too, by a rule about something else; decision 8281's audit):
  an owner payload with `direct`: an owner local or parameter is branded (`&mut Arena[v]`) and a
          `fn` type's or op's parameter cannot name the brand (W-Type; `op`'s clause cannot use an
          owner through its parameter, W-Name), so only a mutex's unbranded payload reaches a
          callback (e.g. let-arena-use-unb-inview-direct-quiet);
  `penv`/`pfnb` with `helper`: a literal handed on that hands its `&mut` payload to a named
          callee (`rh`) may store a borrow behind it by the pointee's type (R-Store clause 2), so
          it is W-ClosureBorrow whatever the carriers do, its `quiet` control too; those routes
          are drawn by the literals called by name (`lit`, `let`, `letenv`) and `op`;
  a `Slots` payload: a `Slots` table is linear, only a handler's field (core.md §2), so a mutex
          holding one is R-Linear (lit-slots-nothing-clause-handed-lock-ext);
  a `dyn` box as the callback: it is no `with_lock` callback (W-Type), and an owner payload is
          not called `direct` (above).
"""
import itertools, os, re, sys

ACT = {"ext": "poke(n); ()", "quiet": "()"}
ACT_STMT = {"ext": "poke(1);", "quiet": ""}

HEAD = """use std::buf::{{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop}};
extern "C" fn poke(a: Int) -> Int {{ a }}
effect Lg {{ tail op lg(n: Int) -> Unit; }}
handler LgF for Lg shared {{ tail lg(n: Int) {{ {act} }} }}
effect Lg2 {{ tail op lg2() -> Unit; }}
handler Lg2H for Lg2 shared {{ tail lg2() {{ () }} }}
struct D: destruct {{ n: Int }} drop[l: Lg] {{ l.lg(self.n) }}
struct E2: destruct {{ n: Int }} drop[l: Lg2] {{ l.lg2() }}
struct Q: forget copy {{ x: Int }}
handler Bk[up: Alloc] for Alloc region up {{ tail alloc(l: Layout) {{ {a} up.alloc(l) }} tail free(m: Mem[_]) {{ {a} up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}
limit soft = names only {{Alloc, Free, Lg, Lg2, Lock}} ground {{heap, block, halt}};
"""

# payload: (type, the statement making `v` from `bk`, {action: body over `x: &mut T`})
def owner_use(kind, o):
    return f"let y = gen_new({o}, Q {{ x: 1 }}); ()" if kind == "pool" else f"let y = alloc_ref({o}, Q {{ x: 1 }}); ()"

PAYLOADS = {
    "arena": ("Arena", "let v = arena[bk]();", owner_use("arena", "*X")),
    "pool": ("Pool[Q]", "let v = pool[bk]();", owner_use("pool", "*X")),
    "tracked": ("Tracked[Q]", "let v = tracked_arena[bk]();", owner_use("tracked", "*X")),
    "none": ("Int", "let v = 1;", "*X = *X + 1"),
}
OWNERS = {"arena", "pool", "tracked"}


def setup(payload):
    return PAYLOADS[payload][1]


def cleanup(payload, call):
    return "destroy m;" if call == "lock" else ("" if PAYLOADS[payload][0] == "Int" else "destroy v;")


def install(body, payload):
    """Wraps `body` in the handlers its payload's carriers come from."""
    inner = f"with bk = Bk[al] {{\n        {body}\n        }}" if payload in OWNERS else body
    return (f"with l = LgF {{\n      with l2 = Lg2H {{\n        {inner}\n      }}\n    }}")


def caps(text, extra=()):
    out = []
    for name, c in (("lk", "Lock"), ("al", "Alloc")):
        if re.search(rf"\b{name}\b", text) or name in extra:
            out.append(f"{name}: {c}")
    return out


def decl(cs):
    return "[" + ", ".join(cs) + "]" if cs else ""


def args(cs):
    return "[" + ", ".join(c.split(":")[0] for c in cs) + "]" if cs else ""


def program(cb, payload, action, where, view, call, act):
    ty, _, use = PAYLOADS[payload]
    if action != "nothing" and payload == "none":
        return None
    # The rows the language cannot spell (the docstring's "Rows not drawn").
    if (payload in OWNERS and call == "direct") or (cb in ("penv", "pfnb") and action == "helper"):
        return None
    if cb == "pfnb" and where == "clause":
        return None
    if where == "clause" and view == "inview":
        return None
    if call == "direct" and cb == "lit":
        return None
    if cb == "op" and (call != "direct" or where == "clause"):
        return None
    tyx = f"&mut {ty}"
    items = ""
    if action == "use":
        body = use.replace("X", "x")
    elif action == "helper":
        items += f"fn rh(y: {tyx}) -> Unit {{ {use.replace('X', 'y')}; () }}\n"
        body = "rh(x)"
    else:
        body = "()"
    lit = f"|x: {tyx}| -> Unit {{ {body}; () }}"
    env = " within soft" if cb == "penv" else ""
    fty = f"fn({tyx}) -> Unit{env}"
    # The callee expression and the statements binding it where the call is.
    if cb in ("penv", "pfnb"):
        g, bind = "f", ""
    elif cb == "lit":
        g, bind = lit, ""
    elif cb == "let":
        g, bind = "g", f"let g = {lit}; "
    elif cb == "letenv":
        g, bind = "g", f"let g: fn({tyx}) -> Unit within soft = {lit}; "
    else:  # op: a perform handing the value to a clause that runs the action
        items += (f"effect Kop {{ tail op kill(x: {tyx}) -> Unit; }}\n"
                  f"handler KopH for Kop {{ tail kill(x: {tyx}) {{ {body}; () }} }}\n")
        g, bind = "k.kill", ""
    target = "&m" if view == "inview" else "m"
    if call == "lock":
        core = f"lk.with_lock({target}, {g})"
    else:
        core = f"{g}(&mut v)" if view == "inview" else f"{g}(v)"
    if cb == "op":
        core = f"with k = KopH {{ {core} }}"
    wrapped = f"within soft {{ {bind}{core} }}" if where == "within" else f"{bind}{core}"
    bound = " within soft" if where in ("fnb",) else ""
    holder_ty = f"&Mutex[{ty}]" if call == "lock" else tyx
    head = HEAD.format(act=ACT[act], a=ACT_STMT[act])
    if cb == "op":
        head = head.replace("Lg2, Lock}", "Lg2, Lock, Kop}")
    pf = [f"f: {fty}"] if cb in ("penv", "pfnb") else []
    passed = [lit] if cb in ("penv", "pfnb") else []
    if where == "clause":
        # The call is a clause's; a `penv` callback is the op's parameter typed `within soft`.
        ps = [f"m: {holder_ty}" if call == "lock" else f"v: {holder_ty}"] + pf
        items += f"effect Crit {{ tail op crit({', '.join(ps)}) -> Unit; }}\n"
        hc = caps(wrapped)
        # A clause row is `handed`: `wrapped` already locks the op's `m: &Mutex[_]` (a rewrite of
        # `&m` to `m` here once took every `&mut` with it, decision 8220).
        items += f"handler Cr{decl(hc)} for Crit {{ tail crit({', '.join(ps)}) {{ {wrapped} }} }}\n"
        made = setup(payload) + (f" let m = mutex<{ty}>(v);" if call == "lock" else "")
        handed = ("&m" if call == "lock" else "&mut v")
        run = f"{made}\n        with c = Cr{args(hc)} {{ c.crit({', '.join([handed] + passed)}) }};\n        {cleanup(payload, call)}\n        ()"
        mc = caps(run + items, ["al"] if payload in OWNERS else ())
        return head + items + f"fn main{decl(mc)}() -> Unit {{\n    {install(run, payload)}\n}}\n"
    if view == "inview":
        made = setup(payload) + (f" let m = mutex<{ty}>(v);" if call == "lock" else "")
        abody = f"{made}\n        {wrapped};\n        {cleanup(payload, call)}\n        ()"
        acs = caps(abody, ["al"] if payload in OWNERS else ())
        items += f"fn app{decl(acs)}({', '.join(pf)}) -> Unit{bound} {{\n    {install(abody, payload)}\n}}\n"
        mcs = acs
        run = f"app{args(acs)}({', '.join(passed)})"
        return head + items + f"fn main{decl(mcs)}() -> Unit {{ {run} }}\n"
    # handed: `main` makes the payload and hands it to `app`.
    ps = [f"m: {holder_ty}" if call == "lock" else f"v: {holder_ty}"] + pf
    abody = f"{wrapped};\n    ()"
    acs = caps(abody)
    items += f"fn app{decl(acs)}({', '.join(ps)}) -> Unit{bound} {{\n    {abody}\n}}\n"
    made = setup(payload) + (f" let m = mutex<{ty}>(v);" if call == "lock" else "")
    handed = "&m" if call == "lock" else "&mut v"
    run = f"{made}\n        app{args(acs)}({', '.join([handed] + passed)});\n        {cleanup(payload, call)}\n        ()"
    mcs = caps(run, ["al"] if payload in OWNERS else ())
    return head + items + f"fn main{decl(mcs)}() -> Unit {{\n    {install(run, payload)}\n}}\n"


CBS = ["penv", "pfnb", "lit", "let", "letenv", "op"]
ACTIONS = ["use", "helper", "nothing"]
WHERES = ["unb", "within", "fnb", "clause"]


def programs():
    progs = {}
    for cb, p, a, w, v, c, act in itertools.product(CBS, PAYLOADS, ACTIONS, WHERES, ["inview", "handed"],
                                                    ["lock", "direct"], ["ext", "quiet"]):
        src = program(cb, p, a, w, v, c, act)
        if src:
            progs[f"{cb}-{p}-{a}-{w}-{v}-{c}-{act}.w"] = src
    return progs


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"carrier-lock-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
