#!/usr/bin/env python3
"""Rule 42 hunt for the FrameAttempt branch (R-FrameAlloc's frame-capability kernel).

One Core W program per route: every frame-allocating op (a nested clause run, a clause 8 cancel
cleanup, a clause 5 recursion, a suspending `dyn` call, `task(f)` over `slots[c]()`) x
frame-capability kind (`Ex`, `Sh`, a pool owner's `alloc`, an arena's `alloc`, the root `al`) x
site (in view, a parameter through one and two calls, a callback, a closure, a handler clause's
Δ_inst) x executor (`WorkStealing`, whose `hop()` moves the task, and `LocalExecutor`), plus each
op inside a `within names only {..}` block that excludes `Alloc` and `Free`; then which `Alloc`
is the frame capability when a callee, `dyn` type or handler takes two or takes another
capability first (`order-*`). The `Spawn` stack's families are retired with deferral (decision
13272): the deferred child's task frame (`child-*`, clause 11), the site inside a deferred child
that captures the capability (`inchild*`), a child's base clause run (`base-*`, clause 16), the
lone starter (`lone-*`, `lone2-*`) and the `Far` `Spawn` handler's two allocators
(`order-far-two-allocs-*`).

Subject rules: R-BoundSupply R-FrameAlloc R-Migrate R-Residual R-Spawn

usage: routes.py --emit DIR (writes `DIR/frame-kernel-<row>.w`); `just matrices frame-kernel` checks every program
and runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt). Results history:
`spikes/frame-kernel/hunt/`.

Skipped combinations:
- Structural: a suspending `dyn` call over a pool's or an arena's `alloc`. A `dyn` type's `Alloc`
  parameter serves one region written in the type (`heap` by default: R-Home "capability `x`
  serves region `p`, but `f` declares `x: Alloc[heap]`"), a `dyn` closure binds no region
  (`for<r: region>[..]` is R-Dyn "a `dyn` closure binds no region"), and naming the owner's region
  (`Alloc[p]`, `Alloc[ar]`) is W-Name "not a region in scope": three tries, not written.
- For size (not ill-formed): `param2` and `callback` (Alloc-site families) only over `Ex`/`Sh`;
  the arena in the Alloc-site families only at view/param (it matched the pool everywhere in the
  first run).
- `explore --unchecked` takes no clause 5 or clause 12 chunk (core.md R-FrameAlloc *Gap*), so a
  rejected `rec-*`/`dyn-*` row that does not fire is not evidence of precision.
- `LocalExecutor` rows only over `Ex` (the others are portable or never move, and
  `LocalExecutor` moves nothing, so they only repeat `ws` rows' verdicts), at a subset of sites.
- `within` rows only in view and over `Ex`/`Sh`/root (a `within` inside a callee is the same
  block, checked as a call).
- The clause 8 cancel family moves in `H`'s `clean` clause: a callback the clause runs would be
  a handler field of closure type, so its `callback` site is a callback around the whole `with`
  (as for every Alloc-site family), not one the clause runs.
"""
import os
import sys

EX = """handler Ex[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { self.n = self.n +% 1; up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
"""
SH = """handler Sh[up: Alloc] for Alloc shared region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
"""

KINDS = ["ex", "sh", "pool", "arena", "root"]
EXECS = {"ws": "WorkStealing", "local": "LocalExecutor"}


def hop(executor):
    return f"fn hop() -> Unit {{ with w = {executor} {{ w.readable() }} }}\n"


def wrap(kind, x):
    """`main`'s body: the frame capability of kind `kind` made, and `x` run with `CAP` naming it."""
    if kind == "ex":
        return f"    with b = Ex[al](0) {{ {x.replace('CAP', 'b')} }};\n"
    if kind == "sh":
        return f"    with b = Sh[al] {{ {x.replace('CAP', 'b')} }};\n"
    if kind == "pool":
        return (
            "    let ar = arena[al]();\n    with ar {\n        let p = pool[ar.alloc]();\n"
            f"        with p {{ {x.replace('CAP', 'p.alloc')} }};\n        destroy p\n    }};\n"
        )
    if kind == "arena":
        return (
            "    let ar = arena[al]();\n"
            f"    with ar {{ {x.replace('CAP', 'ar.alloc')} }};\n    destroy ar;\n"
        )
    return f"    {x.replace('CAP', 'al')};\n"


def program(items, kind, x):
    return "".join(items) + EX + SH + f"fn main[al: Alloc]() -> Int {{\n{wrap(kind, x)}    0\n}}\n"


# ---- B-G. Ops whose frame capability is an `Alloc` the code names: the Alloc's site. ----

SITES = ["view", "param", "param2", "callback", "closure", "clause"]


def sited(site, unit, root):
    """Items and `main` code running `unit(a)` with the frame capability `a` at `site`; `root`
    passes the root `al` alongside, as `al`, for a family whose unit also names it."""
    rp, ra = (", al: Alloc", ", al") if root else ("", "")
    if site == "view":
        return [], unit("CAP")
    if site == "param":
        return [f"fn g1[a: Alloc{rp}]() -> Unit {{ {unit('a')} }}\n"], f"g1[CAP{ra}]()"
    if site == "param2":
        return [
            f"fn g1[a: Alloc{rp}]() -> Unit {{ {unit('a')} }}\n",
            f"fn g2[a: Alloc{rp}]() -> Unit {{ g1[a{ra}]() }}\n",
        ], f"g2[CAP{ra}]()"
    if site == "callback":
        return ["fn gc(cb: fn() -> Unit) -> Unit { cb() }\n"], f"gc(|| -> Unit {{ {unit('CAP')} }})"
    if site == "closure":
        return [], f"let cl = || -> Unit {{ {unit('CAP')} }}; cl()"
    items = [
        "effect Go { tail op go() -> Unit; }\n",
        f"handler Gh[up: Alloc{rp}] for Go {{ tail go() {{ {unit('up')} }} }}\n",
    ]
    return items, f"with e = Gh[CAP{ra}] {{ e.go() }}"


YIELD = "effect Yield { once op yield_(v: Int) -> Unit; }\n"


def nested(within):
    """Clause 6: `Twice` resumes outside its tail position, so the body's second `yield_` runs
    its clause above the first, in a chunk of its Δ_inst `al` held until the body ends."""
    items = [YIELD, "handler Twice[al: Alloc] for Yield shared { once yield_(v: Int) cont k { resume k(()); () } }\n"]
    perf = "s.yield_(1); s.yield_(2)"
    if within:
        perf = f"within names only {{Yield}} {{ {perf} }}"
    return items, lambda a: f"with s = Twice[{a}] {{ {perf}; hop() }}", False


def cancel(within):
    """Clause 8: `op` cancels outside its tail position; the body's unwind crosses `F`'s
    `finally`, which suspends on `c`, so `clean` runs above `op`'s frame in a chunk of `al`."""
    items = [
        "effect Act { once op op() -> Unit; once op clean() -> Unit; }\n",
        "handler H[al: Alloc] for Act shared {\n    once op() cont k { cancel k; () }\n"
        "    once clean() cont k { hop(); resume k(()) }\n}\n",
        "effect T { tail op t() -> Unit; }\n",
        "handler F[c: Act] for T { tail t() { () } finally { shield { c.clean() } } }\n",
    ]
    body = "with f = F[c] { c.op() }"
    if within:
        body = f"within names only {{Act}} {{ {body} }}"
    return items, lambda a: f"with c = H[{a}] {{ {body}; () }}", False


def rec(within):
    """Clause 5: `even` and `odd` suspend and call each other, each frame a chunk of `a`."""
    items = [
        YIELD,
        "handler Sum for Yield shared { once yield_(v: Int) cont k { resume k(()) } }\n",
        "fn even[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); hop(); odd[y, a](i -% 1) } else { () } }\n",
        "fn odd[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); hop(); even[y, a](i -% 1) } else { () } }\n",
    ]
    call = "even[s, ALLOC](4)"
    if within:
        call = f"within names only {{Yield}} {{ {call} }}"
    return items, lambda a: f"with s = Sum {{ {call.replace('ALLOC', a)} }}", False


def dynbox(executor, within):
    """Clause 12: a suspending call of a `dyn` box whose type takes `x: Alloc`; the box itself is
    the root's, so only the frame chunk is `a`'s."""
    call = "f[io, ALLOC](1)"
    if within:
        call = f"within names only {{Io}} {{ {call} }}"

    def unit(a):
        return (
            "let f = dyn[al] fn[g: Io, x: Alloc] |v: Int| -> Unit { g.readable() }; "
            f"with io = {executor} {{ {call.replace('ALLOC', a)} }}; destroy f"
        )

    return [], unit, True


def tasks(within):
    """Clause 1: `Solo`'s `task(f)` takes each task's frame through its table's backing `a`."""
    push = "slot_push_ready(self.s, task(f))"
    if within:
        push = f"within names only {{}} {{ {push} }}"
    items = [
        "effect Exec {\n    once op wait() -> Unit;\n    tail op spawn(f: held fn() -> Unit) -> Unit;\n}\n",
        "handler Solo(s: Slots[Unit, once]) for Exec shared strict cross {\n"
        "    once wait() cont k { slot_push_ready(self.s, k) }\n"
        f"    tail spawn(f: fn() -> Unit) {{ {push} }}\n"
        "    finally {\n        loop {\n"
        "            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }\n"
        "        };\n        slot_drop(self.s)\n    }\n}\n",
    ]
    return items, lambda a: (
        f"with ex = Solo(slots[{a}]()) {{ ex.spawn(|| -> Unit {{ hop() }}); ex.wait(); ex.spawn(|| -> Unit {{ () }}) }}"
    ), False


def alloc_routes():
    fams = {
        "nested": lambda ex, wi: nested(wi),
        "cancel": lambda ex, wi: cancel(wi),
        "rec": lambda ex, wi: rec(wi),
        "dyn": lambda ex, wi: dynbox(EXECS[ex], wi),
        "task": lambda ex, wi: tasks(wi),
    }
    for fam, make in fams.items():
        combos = [(s, k, "ws", False) for s in SITES for k in KINDS if s not in ("param2", "callback") or k in ("ex", "sh")]
        combos = [c for c in combos if c[1] != "arena" or c[0] in ("view", "param")]
        combos += [(s, "ex", "local", False) for s in ["view", "clause"]]
        combos += [("view", k, "ws", True) for k in ["ex", "sh", "root"]]
        if fam == "dyn":
            combos = [c for c in combos if c[1] not in ("pool", "arena")]
        for site, kind, ex, within in combos:
            items, unit, root = make(ex, within)
            more, x = sited(site, unit, root)
            name = f"{fam}-{site}-{kind}-{ex}" + ("-within" if within else "")
            yield name, program([hop(EXECS[ex])] + items + more, kind, x)


# ---- Which `Alloc` is the frame capability: the first `Alloc` after a non-`Alloc` capability
# parameter, or the first of two. `@1`/`@2` are the two supplied, `Ex` (`b2`) or `Sh` (`b1`). A
# handler's second `Alloc` makes and destroys an arena (`A2`), so it is used (else R-UnusedCap
# rejected order-far-two-allocs-sh-first-ws, the control). ----

A2 = "let v = arena[a2](); destroy v; "

TWO = "with b1 = Sh[al] { with b2 = Ex[al](0) { X } }"
SUM = "handler Sum for Yield shared { once yield_(v: Int) cont k { resume k(()) } }\n"
ORDER = {
    "rec-alloc-first": ([YIELD, SUM,
        "fn even[a: Alloc, y: Yield](i: Int) -> Unit { if i > 0 { y.yield_(i); hop(); odd[a, y](i -% 1) } else { () } }\n",
        "fn odd[a: Alloc, y: Yield](i: Int) -> Unit { if i > 0 { y.yield_(i); hop(); even[a, y](i -% 1) } else { () } }\n"],
        "with s = Sum { even[@1, s](4) }"),
    "rec-two-allocs": ([YIELD, SUM,
        "fn even[y: Yield, a: Alloc, z: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); hop(); odd[y, a, z](i -% 1) } else { () } }\n",
        "fn odd[y: Yield, a: Alloc, z: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); hop(); even[y, a, z](i -% 1) } else { () } }\n"],
        "with s = Sum { even[s, @1, @2](4) }"),
    "dyn-alloc-first": ([], "let f = dyn[al] fn[x: Alloc, g: Io] |v: Int| -> Unit { g.readable() }; with io = WorkStealing { f[@1, io](1) }; destroy f"),
    "dyn-two-allocs": ([], "let f = dyn[al] fn[g: Io, x: Alloc, z: Alloc] |v: Int| -> Unit { g.readable() }; with io = WorkStealing { f[io, @1, @2](1) }; destroy f"),
    "nested-two-allocs": ([YIELD, "handler Twice[a1: Alloc, a2: Alloc] for Yield shared { once yield_(v: Int) cont k { " + A2 + "resume k(()); () } }\n"],
        "with s = Twice[@1, @2] { s.yield_(1); s.yield_(2); hop() }"),
    "nested-token-first": ([YIELD, "effect U { tail op u() -> Unit; }\nhandler Uh for U shared { tail u() { () } }\n",
        "handler Twice[t: U, al: Alloc] for Yield shared { once yield_(v: Int) cont k { t.u(); resume k(()); () } }\n"],
        "with uh = Uh { with s = Twice[uh, @1] { s.yield_(1); s.yield_(2); hop() } }"),
    "cancel-two-allocs": ([
        "effect Act { once op op() -> Unit; once op clean() -> Unit; }\n",
        "handler H[a1: Alloc, a2: Alloc] for Act shared {\n    once op() cont k { " + A2 + "cancel k; () }\n"
        "    once clean() cont k { hop(); resume k(()) }\n}\n",
        "effect T { tail op t() -> Unit; }\n",
        "handler F[c: Act] for T { tail t() { () } finally { shield { c.clean() } } }\n"],
        "with c = H[@1, @2] { with f = F[c] { c.op() }; () }"),
}


def order_routes():
    for shape, (items, x) in ORDER.items():
        for first, second, tag in [("b2", "b1", "ex-first"), ("b1", "b2", "sh-first")]:
            body = x.replace("@1", first).replace("@2", second)
            yield f"order-{shape}-{tag}-ws", program([hop("WorkStealing")] + items, "root", TWO.replace("X", body))


def programs():
    return {f"{name}.w": text
            for name, text in [*alloc_routes(), *order_routes()]}


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for row, text in programs().items():
        with open(os.path.join(sys.argv[2], f"frame-kernel-{row}"), "w") as f:
            f.write(text)


if __name__ == "__main__":
    main()
