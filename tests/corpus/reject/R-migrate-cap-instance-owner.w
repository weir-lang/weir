// corpus.md §5.P.2 R-migrate-cap-instance-owner ❌ R-Bound: an arena made by a clause over its exclusive Δ_inst `Alloc` (an op result, a `resume` value, handler state, a capability parameter's clause) is released implicitly after a migration point, entering `Trace` on the thread the task moved to
// Decision 2901 (hole). `G[t]`'s `give` makes an arena over `t`, so the owner it hands out depends on `g`'s instance; its release (or an allocation through it) is a use of every capability whose instance or state the owner depends on, so holding it across `io.readable()` uses `g` after the migration: `g: shared` is required of each callee (R-Bound at the supply) and of the clause or callee running a migrating callback (R-Migrate). Shapes: an op result (`result`), a `once` op's `resume` value (`resumed`), a with's state (`state`), a handler's `finally` over a capability parameter (`d_finally`), a clause and a callee running a migrating callback (`d_clause`, `d_callee`). Migration monitor.
//~ ERROR R-Bound @25
//~ ERROR R-Bound @26
//~ ERROR R-Bound @27
//~ ERROR R-Bound @28
handler Trace[up: Alloc](tag: Int) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Give { tail op give() -> Arena; }
handler G[c: Alloc](tag: Int) for Give { tail give() { let a = arena[c](); with a { let x = rc[a.alloc](5); destroy x; }; a } }
effect Once { once op give() -> Arena; }
handler O[c: Alloc](tag: Int) for Once { once give() cont k { let a = arena[c](); with a { let x = rc[a.alloc](5); destroy x; }; resume k(a) } }
effect U { tail op u() -> Int; }
handler H[g: Give](tag: Int) for U { tail u() { 1 } finally { let b = g.give(); with io = WorkStealing { io.readable() }; () } }
handler Hold(a: Arena) for U { tail u() { 1 } }
effect Run { tail op run(f: fn(Int) -> Int) -> Int; }
handler R[g: Give](tag: Int) for Run { tail run(f: fn(Int) -> Int) { let b = g.give(); f(1) } }
fn result[g: Give]() -> Int { let b = g.give(); with io = WorkStealing { io.readable() }; 0 }
fn resumed[o: Once]() -> Int { let b = o.give(); with io = WorkStealing { io.readable() }; 0 }
fn state[g: Give]() -> Int { with h = Hold(g.give()) { with io = WorkStealing { io.readable() }; 1 } }
fn callee[g: Give](f: fn(Int) -> Int) -> Int { let b = g.give(); f(1) }
fn d_result[al: Alloc]() -> Int { with t = Trace[al](0) { with g = G[t](0) { result[g]() } } }
fn d_resumed[al: Alloc]() -> Int { with t = Trace[al](0) { with o = O[t](0) { resumed[o]() } } }
fn d_state[al: Alloc]() -> Int { with t = Trace[al](0) { with g = G[t](0) { state[g]() } } }
fn d_finally[al: Alloc]() -> Int { with t = Trace[al](0) { with g = G[t](0) { with h = H[g](0) { h.u() } } } }
fn d_clause[al: Alloc]() -> Int {
    with t = Trace[al](0) { with g = G[t](0) { with r = R[g](0) { r.run(|v: Int| -> Int { with io = WorkStealing { io.readable() }; v }) } } }
}
fn d_callee[al: Alloc]() -> Int {
    with t = Trace[al](0) { with g = G[t](0) { callee[g](|v: Int| -> Int { with io = WorkStealing { io.readable() }; v }) } }
}
fn main[al: Alloc]() -> Int { d_result[al]() +% d_resumed[al]() +% d_state[al]() +% d_finally[al]() +% d_clause[al]() +% d_callee[al]() }
