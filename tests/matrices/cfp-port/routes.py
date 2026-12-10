#!/usr/bin/env python3
"""Routes of decision 6863: a capability captured through a chain of closures.

The round gate's fresh-seed fuzzer (`WEIR_MUT_SEED=3132176034`, mutant 164675) found a checker
panic in `Captures::take`: a closure capturing a closure literal ran that literal's body by name
with its capability bindings renamed only in part (`ClosureSite::remap`: `node` and `state`, not
the frame capability or `inside`), so a closure literal inside read a frame capability's node in
the numbering of the code the captured literal was written in. The `moved` routes found a
second such crossing: a closure moved into a task (`move(f)`) kept its literal unrenamed.

One Core W program per route (decision 13272: closure-frame-panic on tasks, the matrix of the review of
PortGen, spikes/r13000-review-portgen/): closure nesting depth 1, 2, 3 (`f1` does the innermost thing,
`fk` reaches `f(k-1)`, `main` reaches the last) x what the innermost does with what it captures (`spawn`
on the captured task executor, a counted call `rec` whose frame is a chunk of the captured frame
capability, an `alloc` and `free` across `hop()`) x how each level reaches the one below (calls it,
stores it in a struct, hands it to a callee, hands it to a task that captures it, moves it into a
`cross` executor's held task, returns it from a block) x the capability (a `TExec` whose `Slots` table
a `shared` allocator `Pass`, an exclusive `Count` or a pool owner's `alloc` backs) x the executor
`hop()` and `rec` suspend under (`WorkStealing`, which moves the task, or `LocalExecutor`) x padding
(eight `let`s before the capability, so a node read in the wrong numbering is past the end of a
closure's locals rather than an unrelated local of it). The `Spawn` stack's forms (`spawn_local`, the
suspension beside a pending child, the `cross` `Spawn` handler `Fx`) are retired with deferral. A
program is named `d{depth}-{action}-{reach}-{kind}-{ex}[-pad]`. An unchecked run takes no clause-5
chunk (core.md R-FrameAlloc *Gap*), so the checked run is the counted call's witness.

Subject rules: R-Migrate R-Spawn

usage: routes.py --emit DIR (writes `DIR/cfp-port-<row>.w`); `just matrices cfp-port` checks every
program and runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt).
Results history: `spikes/closure-frame-panic/`, spikes/r13000-review-portgen/matrices/cfp-oracle.log.
"""
import os
import sys

ITEMS = """handler Count[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { self.n = self.n +% 1; up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
handler Pass[up: Alloc] for Alloc shared region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
effect Tasks {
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
effect P { once op a() -> Unit; }
handler H for P { once a() cont k { resume k(()) } }
fn run(cb: fn() -> Unit) -> Unit { cb() }
struct Hold: forget { f: fn() -> Unit }
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Run(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        slot_drop(self.s)
    }
}
"""

EXECS = {"ws": "WorkStealing", "local": "LocalExecutor"}
DEPTHS = [1, 2, 3]
KINDS = ["shared", "excl", "owner"]

# The innermost closure's body, `P` naming the frame capability, `E` the executor.
ACTIONS = {
    "spawn": "n.spawn(|| -> Unit { hop() })",
    "counted": "with io = E { rec[io, P](2) }",
    # An owner's `alloc` is no receiver an op is written on: `grab` performs it there.
    "alloc": "let m = P.alloc(unsafe { layout_new(64usize, 8usize) }); hop(); P.free(m)",
    # The enclosing code spawned a child on `n` first: it is pending at `h.a()`.
}
GRAB = "fn grab[c: Alloc]() -> Unit { let m = c.alloc(unsafe { layout_new(64usize, 8usize) }); hop(); c.free(m) }\n"

# An expression running closure `X`. A `fn` value read out of a field or returned by a call has
# no summary and is never called (W-FnValue): a struct holds it while it is called by name, and
# a block returns it. `moved` hands it to a spawned child by `move(…)` (R-Held clause 4); only
# `main` can: a closure captures `f(k-1)` by reference and cannot move it (W-Move), so `moved` is
# drawn at depth 1 alone. `child`'s nursery is `cn`, apart from `alloc`'s `m` (W-Name).
REACHES = {
    "call": "X()",
    "struct": "{ let s = Hold { f: X }; X() }",
    "callee": "run(X)",
    "child": "with cn = TExec[th](slots[al]()) { cn.spawn(|| -> Unit { X() }) }",
    "moved": "with ex = Run(slots[al]()) { ex.spawn(move(X) || -> Unit { X() }) }",
    "returns": "{ let g = { X }; g() }",
}

PAD = "    " + " ".join(f"let z{i} = {i};" for i in range(8)) + "\n"


def wrap(kind, body):
    """`main`'s body: the frame capability (`p`, or `pl.alloc`) and the nursery `n` over it,
    `body` inside."""
    if kind == "shared":
        return f"    with p = Pass[al] {{ with n = TExec[th](slots[p]()) {{ {body} }} }};\n"
    if kind == "excl":
        return f"    with p = Count[al](0) {{ with n = TExec[th](slots[al]()) {{ {body} }} }};\n"
    return (
        "    let ar = arena[al]();\n    with ar {\n        let pl = pool[ar.alloc]();\n"
        f"        with pl {{ with n = TExec[th](slots[al]()) {{ {body} }} }};\n        destroy pl\n    }};\n"
    )


def program(depth, action, reach, kind, ex, pad):
    executor = EXECS[ex]
    head = ITEMS + GRAB + f"fn hop() -> Unit {{ with w = {executor} {{ w.readable() }} }}\n"
    head += "fn rec[io: Io, a: Alloc](k: Int) -> Unit { if k > 0 { rec[io, a](k -% 1); io.readable() } else { io.readable() } }\n"
    cap = "pl.alloc" if kind == "owner" else "p"
    act = ACTIONS[action]
    if action == "alloc" and kind == "owner":
        act = "grab[P]()"
    act = act.replace("E {", f"{executor} {{").replace("P", cap)
    reach_x = REACHES[reach]
    lines = []
    lines.append(f"let f1 = || -> Unit {{ {act}; }};")
    for k in range(2, depth + 1):
        lines.append(f"let f{k} = || -> Unit {{ {reach_x.replace('X', f'f{k - 1}')}; }};")
    lines.append(f"{reach_x.replace('X', f'f{depth}')};")
    lines.append("()")
    body = "\n            ".join(lines)
    main = wrap(kind, body)
    return head + "fn main[th: Threads, al: Alloc]() -> Int {\n" + (PAD if pad else "") + main + "    0\n}\n"


def routes():
    for depth in DEPTHS:
        for action in ACTIONS:
            for reach in REACHES:
                if reach == "moved" and depth > 1:
                    continue
                for kind in KINDS:
                    for ex in EXECS:
                        for pad in (False, True):
                            name = f"d{depth}-{action}-{reach}-{kind}-{ex}" + ("-pad" if pad else "")
                            yield name, program(depth, action, reach, kind, ex, pad)


def programs():
    return {f"{name}.w": text for name, text in routes()}


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for row, text in programs().items():
        with open(os.path.join(sys.argv[2], f"cfp-port-{row}"), "w") as f:
            f.write(text)


if __name__ == "__main__":
    main()
