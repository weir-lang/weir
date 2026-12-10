#!/usr/bin/env python3
"""Route matrix of finding 7388: a task enters a capability bound outside it through a handler
it installs, an owner it makes, or a callee, clause or closure that does one of those, over that
capability (its Δ_inst or backing), so the capability's clauses run on the task's thread.

Subject rules: R-Conform R-Dyn R-FrameAlloc R-Owner R-Par R-Spawn

usage: routes.py --emit DIR (writes DIR/spawn-backing-<row>.w); `just matrices spawn-backing` checks
every program and runs the monitors over the accepted ones (scripts/matrices.py,
tests/matrices/list.txt).

Program `<recv>-<use>-<route>-<form>-<depth>`:
  recv   the outer capability `t`, an `Alloc` handler over the root `al` installed by `main`:
         `excl` an exclusive receiver with a field (affine), `shmut` a `shared` one with a `mut`
         field (affine, R-SharedState clause 4), `shared` a `shared` one with no `mut` field
         (portable), `stateless` an exclusive one with no field (portable, R-ShareCap clause 6).
  use    what the task does with `a`, the outer `t` as the route hands it on: `new` boxes
         through `a`; `arena` makes an arena over `a` and boxes in it; `pool` makes a pool over
         `a` and allocates a node in it; `canon` installs a canonical handler given `a` and
         performs on it; `user` installs a user handler of another effect given `a`, whose
         clause boxes through it, and performs on it; `userc` installs as `user` does and hands
         the installed capability to a callee that performs on it (`gg[w]()`). Precision
         guards, with no use of `a` at run time: `quietu` installs the user handler and performs
         nothing, `quieta` makes an arena over `a` and destroys it unused. The uses that installed
         `NurseryOn[a]` (`nursery`, `nlocal`, `nurseryc`, `nurseryh`, `fwd`, `quiet`: an inner
         child's frame a chunk of `a` at its deferred start, R-FrameAlloc clause 11) are retired
         with deferral (decision 13272); a task installing an executor over a capability bound
         outside it is the generator's `child_installs_over`.
  route  how the child reaches that code with `t`: `direct` in its body; `callee` a call
         `g[t]()` of a function doing it; `closure` a let-bound closure doing it, called;
         `handed` a closure doing it handed to `run0`; `dyn` a `dyn` literal doing it, called;
         `clause` a user handler `Run[t]` installed in the child, whose clause does it.
  form   how the task starts: `held` a task of `main`'s `Pool` over the root `al`, two `par`
         workers (was `cross`, a `NurseryOn[al]` child); `heldt` one of a `Pool` over `t` (the
         witness's outer executor; was `crosst`); `held2`, `held3` a task of an executor a task
         (of two) around it installs (was `cross2`, `cross3`); `par` a `par` branch; `portable`
         the argument for a `portable` callback parameter that its holder hands a task of an
         executor it installs. The same-thread `spawn_local` guard (`local`) and the `elsewhere`
         child of a `cross` `Spawn` clause are retired (decision 13272).
  depth  the route's nesting, 1 to 3: `callee` a callee calling a callee given `c`, `closure` a
         closure calling a closure, `handed` a handed closure handing one on, `clause` a clause
         installing `Run2[c]` and performing on it; `direct` and `dyn` are drawn at depth 1 only.

Results history (the base's and the fix's tables): spikes/r7600-spawn/.
"""
import itertools, os, sys


RECVS = {
    "excl": ("Trace", "(tag: Int)", "", "(0)"),
    "shmut": ("TraceM", "(mut tag: Int)", " shared", "(0)"),
    "shared": ("TraceS", "(tag: Int)", " shared", "(0)"),
    "stateless": ("TraceZ", "", "", ""),
}
USES = ("new", "arena", "pool", "canon", "user", "userc", "quietu", "quieta")
ROUTES = ("direct", "callee", "closure", "handed", "dyn", "clause")
FORMS = ("held", "heldt", "held2", "held3", "par", "portable")
DEPTHS = (1, 2, 3)

ALLOC_CLAUSES = ("{ tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } "
                 "tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }")

HEAD = f"""struct S: forget {{ v: Int }}
effect Go {{ tail op go() -> Unit; }}
effect Mk<Self_> {{ fallible op mk(x: Self_) -> Unit row {{ Alloc }}; }}
handler Via[a: Alloc] for Go {{ tail go() {{ let b = new[a] S {{ v: 1 }}; destroy b }} }}
handler MkH[a: Alloc] for Mk<Int> {{ fallible mk(x: Int) {{ let b = new[a] S {{ v: x }}; destroy b }} }}
canon Mk<Int> = MkH;
fn run0(g: fn() -> Unit) -> Unit {{ g() }}
fn gg[w: Go]() -> Unit {{ w.go() }}
"""

HELD = """effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }
        };
        slot_drop(self.s)
    }
}
"""


def use(u, a):
    return {
        "new": f"let b = new[{a}] S {{ v: 1 }}; destroy b",
        "arena": f"let r = arena[{a}](); with r {{ let b = new[r.alloc] S {{ v: 1 }}; destroy[] b }}; destroy r",
        "pool": f"let p = pool[{a}](); let g = gen_new(p, 1); destroy p",
        "canon": f"with h = canon Mk<Int>[{a}] {{ h.mk(1) }}",
        "user": f"with w = Via[{a}] {{ w.go() }}",
        "userc": f"with w = Via[{a}] {{ gg[w]() }}",
        "quietu": f"with w = Via[{a}] {{ () }}",
        "quieta": f"let r = arena[{a}](); destroy r",
    }[u]


def nest(route, depth, cap, items, u):
    """The child's code reaching the use over `cap` through `depth` levels of `route`."""
    if depth == 0:
        return use(u, cap)
    if route == "callee":
        items.append(f"fn g{depth}[c: Alloc]() -> Unit {{ {nest(route, depth - 1, 'c', items, u)} }}\n")
        return f"g{depth}[{cap}]()"
    if route == "clause":
        code = nest(route, depth - 1, "c", items, u)
        items.append(f"handler Run{depth}[c: Alloc] for Go {{ tail go() {{ {code} }} }}\n")
        return f"with w{depth} = Run{depth}[{cap}] {{ w{depth}.go() }}"
    code = nest(route, depth - 1, "c" if route == "dyn" else cap, items, u)
    return {
        "direct": code,
        "closure": f"let h{depth} = || -> Unit {{ {code} }}; h{depth}()",
        "handed": f"run0(|| -> Unit {{ {code} }})",
        "dyn": f"let d = dyn[al] fn[c: Alloc] || -> Unit {{ {code} }}; d[{cap}](); destroy d",
    }[route]


def program(recv, u, route, form, depth):
    h, fields, mode, args = RECVS[recv]
    items = [HEAD, f"handler {h}[up: Alloc]{fields} for Alloc region up{mode} {ALLOC_CLAUSES}\n"]
    cap = "u" if form == "par" else "t"
    body = nest(route, depth, cap, items, u)
    caps = ["al: Alloc", "th: Threads"]
    child = f"|| -> Unit {{ {body} }}"
    if form != "par":
        items.append(HELD)
    if form == "held":
        start = f"with ex = Pool[th](slots[al]()) {{ ex.spawn({child}); () }}"
    elif form == "heldt":
        start = f"with ex = Pool[th](slots[t]()) {{ ex.spawn({child}); () }}"
    elif form in ("held2", "held3"):
        start = f"with e2 = Pool[th](slots[al]()) {{ e2.spawn({child}); () }}"
        if form == "held3":
            start = f"with e3 = Pool[th](slots[al]()) {{ e3.spawn(|| -> Unit {{ {start} }}); () }}"
        start = f"with ex = Pool[th](slots[al]()) {{ ex.spawn(|| -> Unit {{ {start} }}); () }}"
    elif form == "par":
        pal = ", al: Alloc" if route == "dyn" else ""
        items.append(f"handler Pr[th: Threads{pal}, u: Alloc] for Go shared cross {{\n"
                     f"    tail go() {{ par[th] i in 0..2 {{ {body} }} }}\n}}\n")
        start = f"with w = Pr[th{', al' if pal else ''}, t] {{ w.go() }}"
    else:
        items.append("fn runp[th: Threads, al: Alloc](f: fn() -> Unit portable) -> Unit "
                     "{ with n = Pool[th](slots[al]()) { n.spawn(|| -> Unit { f() }); () } }\n")
        start = f"runp[th, al]({child})"
    main = (f"fn main[{', '.join(caps)}]() -> Int {{\n    with t = {h}[al]{args} {{\n"
            f"        {start};\n        1\n    }}\n}}\n")
    return "".join(items) + main


def programs():
    out = {}
    for recv, u, route, form, depth in itertools.product(RECVS, USES, ROUTES, FORMS, DEPTHS):
        if depth == 1 or route not in ("direct", "dyn"):
            out[f"{recv}-{u}-{route}-{form}-{depth}"] = program(recv, u, route, form, depth)
    return out


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"spawn-backing-{n}.w"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
