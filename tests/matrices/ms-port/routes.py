#!/usr/bin/env python3
"""migrate-spawn (decision 6604) on tasks (decision 13272; the matrix of the review of PortGen,
spikes/r13000-review-portgen/). A task's frame is a chunk of the
`Slots` table the frame capability backs (`TExec[th](slots[b]())`), taken at the hand-over and
given back where the task ends, on a `par` worker; the task moves itself (`hop`) or not. Sites as
migrate-spawn's: the spawn in the body (`view`), in a callee given the `Tasks` capability
(`param`, `param2`), a callee spawning a callback (`callback`), a closure (`closure`), a clause
(`clause`). Allocators: exclusive stateful `excl`, `shared`, a pool owner's `alloc`. The body
spawns first or after `yield_now()` (`-y`).

Subject rules: R-Migrate R-Spawn R-FrameAlloc R-ShareCap R-Held R-Bound

usage: routes.py --emit DIR (writes `DIR/ms-port-<row>.w`); `just matrices ms-port` checks every program
and runs the monitors over the accepted ones. The deferred start's dimension (`BETWEEN`, what the body
does before a pending child starts, decision 9120) is retired with deferral.
"""
import itertools, os, sys

EXEC = """effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler TExec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
            }
        };
        slot_drop(self.s)
    }
}
"""
ALLOCS = {
    "excl": ("Ex[al](0)", "handler Ex[up: Alloc](mut n: Int) for Alloc region up {\n    tail alloc(l: Layout) { self.n = self.n +% 1; up.alloc(l) }\n    tail free(p: Mem[_]) { up.free(p) }\n    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }\n}\n"),
    "shared": ("Sh[al]", "handler Sh[up: Alloc] for Alloc shared region up {\n    tail alloc(l: Layout) { up.alloc(l) }\n    tail free(p: Mem[_]) { up.free(p) }\n    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }\n}\n"),
    "pool": (None, ""),
}
SITES = ["view", "param", "param2", "callback", "closure", "clause"]
CHILDREN = {"hop": "|| -> Unit { hop(); }", "unit": "|| -> Unit { () }"}


def program(site, alloc, executor, kid, y):
    items = [EXEC, f"fn hop() -> Unit {{ with w = {executor} {{ w.readable() }} }}\n"]
    child = CHILDREN[kid]
    if site == "view":
        inner = f"n.spawn({child}); ()"
    elif site in ("param", "param2"):
        items.append(f"fn g1[s: Tasks]() -> Unit {{ s.spawn({child}) }}\n")
        inner = "g1[n]()"
        if site == "param2":
            items.append("fn g2[s: Tasks]() -> Unit { g1[s]() }\n")
            inner = "g2[n]()"
    elif site == "callback":
        items.append("fn gc[s: Tasks](cb: fn() -> Unit) -> Unit { s.spawn(|| -> Unit { cb() }) }\n")
        inner = "gc[n](|| -> Unit { hop() })"
    elif site == "closure":
        inner = f"let c = || -> Unit {{ n.spawn({child}) }}; c()"
    else:
        items.append("effect Go { tail op go() -> Unit; }\n")
        items.append(f"handler Sp[s: Tasks] for Go {{ tail go() {{ s.spawn({child}) }} }}\n")
        inner = "with e = Sp[n] { e.go() }"
    if y:
        inner = "n.yield_now(); " + inner
    ctor, decl = ALLOCS[alloc]
    items.append(decl)
    nest = f"with n = TExec[th](slots[{'p.alloc' if alloc == 'pool' else 'b'}]()) {{ {inner} }}"
    if alloc == "pool":
        body = ("    let ar = arena[al]();\n    with ar {\n        let p = pool[ar.alloc]();\n"
                f"        with p {{ {nest} }};\n        destroy p\n    }};\n")
    else:
        body = f"    with b = {ctor} {{ {nest} }};\n"
    return "".join(items) + f"fn main[th: Threads, al: Alloc]() -> Int {{\n{body}    0\n}}\n"


def main():
    os.makedirs(sys.argv[2], exist_ok=True)
    for site, alloc, ex, kid, y in itertools.product(SITES, ALLOCS, ["WorkStealing", "LocalExecutor"], CHILDREN, [False, True]):
        if ex == "LocalExecutor" and alloc != "excl":
            continue
        name = f"ms-port-{site}-{alloc}-{'ws' if ex == 'WorkStealing' else 'local'}-{kid}{'-y' if y else ''}.w"
        open(os.path.join(sys.argv[2], name), "w").write(program(site, alloc, ex, kid, y))


if __name__ == "__main__":
    main()
