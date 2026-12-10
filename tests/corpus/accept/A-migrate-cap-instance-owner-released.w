// corpus.md §5.P.2 A-migrate-cap-instance-owner-released ✅ R-migrate-cap-instance-owner's neighbour: the arena an op result hands out is released before the migration point, or the executor does not migrate
// Decision 2901. `released` destroys `b` before `io.readable()`, so nothing uses `g` after it; `local` keeps `b` across a `LocalExecutor` suspension, which leaves the task on its thread (value 3; the other paths end in the executor's cancellation halt).
//~ OUTCOME value 3
handler Trace[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Give { tail op give() -> Arena; }
handler G[c: Alloc] for Give { tail give() { let a = arena[c](); with a { let x = rc[a.alloc](5); destroy x; }; a } }
fn released[g: Give]() -> Int { let b = g.give(); destroy b; with io = WorkStealing { io.readable() }; 1 }
fn local[g: Give]() -> Int { let b = g.give(); with io = LocalExecutor { io.readable() }; 2 }
fn d_released[al: Alloc]() -> Int { with t = Trace[al] { with g = G[t] { released[g]() } } }
fn d_local[al: Alloc]() -> Int { with t = Trace[al] { with g = G[t] { local[g]() } } }
fn main[al: Alloc]() -> Int { d_released[al]() +% d_local[al]() }
