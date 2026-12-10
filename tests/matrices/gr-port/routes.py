#!/usr/bin/env python3
"""guard-repoint (decision 7050) on tasks (decision 13272; the matrix of the review of PortGen,
spikes/r13000-review-portgen/): the holds a task does not snapshot
(`struct`: a struct field holding the borrow, read through the captured struct). The task writes
`d.x` and reads through `w.p` (wt, rw) or only reads (ro); the body, after `yield_now()`, re-points
`w.p` at `d.x` by each of guard-repoint's routes, or by none (`none`: `none-ro` is the accepted
neighbour, the task's read beside a body that writes nothing it reads).

Subject rules: R-Loan R-Spawn W-ClosureBorrow R-Store

usage: routes.py --emit DIR (writes `DIR/gr-port-<row>.w`); `just matrices gr-port` checks every program
and runs the monitors over the accepted ones. The borrow-typed holds a task snapshots (decision
13197) and the pending child's start are retired.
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
HEADER = """struct N: forget { x: Int, y: Int }
struct W: forget { p: &Int }
effect Tick { tail op tick() -> Unit; }
effect Rpe { tail op rp(p: &mut &Int, q: keep &Int) -> Unit; }
handler Rp for Rpe { tail rp(p: &mut &Int, q: &Int) { *p = q; } }
fn repoint(p: &mut &Int, q: &Int) -> Unit { *p = q; }
handler Susp for Tick { tail tick() { () } finally { with io = LocalExecutor { io.readable() } } }
handler Catch for Throw { raise throw(m: Str) { () } }
fn both(a: Unit, b: Unit) -> Unit { () }
fn wait() -> Unit { with io = LocalExecutor { io.readable() } }
fn run(f: fn() -> Int) -> Int { f() }
"""
# A `finally` that re-points: storing `self.q` through `self.p` is R-Store, and handing both
# from `*self` to `repoint` R-Loan (*Handing*) at the handler, so every `finally` program is
# refused there; it is in the header of those programs alone.
FINALLY = ("handler RpF(p: &mut &Int, q: &Int) for Tick { tail tick() { () } "
           "finally { repoint(self.p, self.q) } }\n")


# `none` (the accepted neighbour) re-points nothing beside the task.
ROUTES = ["guard", "line", "callee", "clause", "finally", "none"]
ACTS = ["wt", "rw", "ro"]


def program(route, act):
    write = "d.x = 5;"
    read = "let u = *w.p;"
    body = {"wt": f"{write} {read}", "rw": f"{read} {write}", "ro": f"{read} let z = d.x;"}[act]
    spawn = f"n.spawn(|| -> Unit {{ {body} }})"
    line = "w.p = &d.x;"
    rp = {"line": line, "callee": "repoint(&mut w.p, &d.x);", "clause": "with h = Rp { h.rp(&mut w.p, &d.x) };",
          "finally": "with h = RpF(&mut w.p, &d.x) { () };", "none": ""}
    if route == "guard":
        inner = f'with c = Catch {{ both({spawn}, c.throw("x") on_abort {{ {line} }}) }};'
    else:
        inner = f"{spawn}; {rp[route]}"
    header = EXEC + HEADER + (FINALLY if route == "finally" else "")
    return (header + "fn main[th: Threads, al: Alloc]() -> Int {\n"
            "    let d = N { x: 0, y: 0 };\n    let s = 0;\n    let w = W { p: &s };\n"
            f"    with n = TExec[th](slots[al]()) {{\n        n.yield_now();\n        {inner}\n        ()\n    }};\n    0\n}}\n")


os.makedirs(sys.argv[2], exist_ok=True)
for route, act in itertools.product(ROUTES, ACTS):
    open(os.path.join(sys.argv[2], f"gr-port-{route}-{act}.w"), "w").write(program(route, act))
