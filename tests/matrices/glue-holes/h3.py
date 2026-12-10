#!/usr/bin/env python3
"""H3 routes (prefix h3-own-): a `terminal` clause running the backing of an owner whose clause
loops (decision 6842). The owner reaches the clause as an op argument by value, in the handler's
state, through a callee or a closure, or made in the clause over a Δ_inst `Alloc` (in view:
decision 6090).

Owner backings (`c`): L an `Alloc` whose `alloc` loops, FL one whose `free` loops, Q one
forwarding both to the root (the neighbour).
"""

probes = {}


def add(name, route, src):
    probes[name] = (route, src.strip() + "\n")


FWD = "tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) }"
BACKINGS = {
    "L": "tail alloc(l: Layout) { loop {} } tail free(m: Mem[_]) { up.free(m) }",
    "FL": "tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { loop {} }",
    "Q": FWD,
}
for c, clauses in BACKINGS.items():
    pre = ("struct S: forget { v: Int }\nhandler Spin[up: Alloc] for Alloc region up { "
           f"{clauses} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}")
    mk = "let b: Box[a] S = with a { new[a.alloc] S { v: 1 } }; destroy b;"
    main_open = "fn main[pr: Process, al: Alloc]() -> Unit { with s = Spin[al] { let a = arena[s]();"
    add(f"h3-own-byvalue-{c}-T", "op argument Arena by value, allocated through in the terminal clause",
        f"""{pre}
effect Die {{ terminal op die(a: Arena) -> !; }}
handler Fail[pr: Process] for Die {{ terminal die(a: Arena) {{ {mk} pr.abort() }} }}
{main_open} with f = Fail[pr] {{ f.die(a) }} }} }}""")
    add(f"h3-own-state-{c}-T", "an Arena in the handler's state, allocated through in the terminal clause",
        f"""{pre}
effect Die {{ terminal op die() -> !; }}
handler Fail[pr: Process](a: Arena) for Die {{ terminal die() {{ let r = alloc_ref(self.a, S {{ v: 1 }}); pr.abort() }} }}
{main_open} with f = Fail[pr](a) {{ f.die() }} }} }}""")
    add(f"h3-own-callee-{c}-T", "op argument Arena handed to a helper allocating through it, called in the terminal clause",
        f"""{pre}
fn mk(a: Arena) -> Unit {{ {mk} () }}
effect Die {{ terminal op die(a: Arena) -> !; }}
handler Fail[pr: Process] for Die {{ terminal die(a: Arena) {{ mk(a); pr.abort() }} }}
{main_open} with f = Fail[pr] {{ f.die(a) }} }} }}""")
    add(f"h3-own-closure-{c}-T", "op argument Arena allocated through by a closure the terminal clause calls",
        f"""{pre}
effect Die {{ terminal op die(a: Arena) -> !; }}
handler Fail[pr: Process] for Die {{ terminal die(a: Arena) {{ let c = || -> Unit {{ let r = alloc_ref(a, S {{ v: 1 }}); () }}; c(); pr.abort() }} }}
{main_open} with f = Fail[pr] {{ f.die(a) }} }} }}""")
    add(f"h3-own-tracked-{c}-T", "op argument Tracked by value, destroyed (released through its backing) in the terminal clause",
        f"""{pre}
effect Die {{ terminal op die(t: Tracked) -> !; }}
handler Fail[pr: Process] for Die {{ terminal die(t: Tracked) {{ destroy t; pr.abort() }} }}
fn main[pr: Process, al: Alloc]() -> Unit {{ with s = Spin[al] {{ let t = tracked_arena[s](); let r = alloc_ref(t, S {{ v: 1 }}); with f = Fail[pr] {{ f.die(t) }} }} }}""")
    add(f"h3-own-delta-{c}-T", "the terminal clause makes an Arena over its Δ_inst Alloc and allocates through it (in view)",
        f"""{pre}
effect Die {{ terminal op die() -> !; }}
handler Fail[pr: Process, ba: Alloc] for Die {{ terminal die() {{ let a = arena[ba](); {mk} pr.abort() }} }}
fn main[pr: Process, al: Alloc]() -> Unit {{ with s = Spin[al] {{ with f = Fail[pr, s] {{ f.die() }} }} }}""")
    add(f"h3-own-unused-{c}-T", "the neighbour: the terminal clause is handed an Arena and leaves it unused",
        f"""{pre}
effect Die {{ terminal op die(a: Arena) -> !; }}
handler Fail[pr: Process] for Die {{ terminal die(a: Arena) {{ pr.abort() }} }}
{main_open} with f = Fail[pr] {{ f.die(a) }} }} }}""")
    add(f"h3-own-generic-{c}-T", "a generic handler's terminal clause destroys its T, instantiated with a Tracked owner",
        f"""{pre}
effect Die<T> {{ terminal op die(t: T) -> !; }}
handler Fail<T>[pr: Process] for Die<T> {{ terminal die(t: T) {{ destroy t; pr.abort() }} }}
fn main[pr: Process, al: Alloc]() -> Unit {{ with s = Spin[al] {{ let t = tracked_arena[s](); let r = alloc_ref(t, S {{ v: 1 }}); with f = Fail<Tracked[S]>[pr] {{ f.die(t) }} }} }}""")
