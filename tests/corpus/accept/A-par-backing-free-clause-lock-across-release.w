// corpus.md §5.K.52 A-par-backing-free-clause-lock-across-release ✅ R-Par: A-par-backing-clause-lock-across-refill with the `par` in the backing's `free` clause, run as the arena the lock is held across is released
// The arena's release owes its chunk's `free`, which runs once the step dropping the arena ends, as frames on that thread's stack (`M::drain`). Before decision 11410 it ran on a nested Rust loop, which the other branch's refill buried: 21 of 42 paths ended deadlocked.
//~ EVERY value 7
effect G { tail op set(v: Int) -> Unit; }
handler Cell(n: Atomic[Int]) for G shared cross {
    tail set(v: Int) { atomic_store(&self.n, v, Relaxed) }
}
handler B0[up: Alloc, g: G, th: Threads] for Alloc region up shared cross {
    tail alloc(ly: Layout) { up.alloc(ly) }
    tail free(m: Mem[_]) { par[th] j in 0..2 { g.set(j) }; up.free(m) }
    tail resize(m: &mut Mem[_], ly: Layout) { up.resize(m, ly) }
}
effect H { tail op hold() -> Unit; tail op crit() -> Unit; }
handler Hh[l: Lock, al: Alloc, g: G, th: Threads](m: Mutex[Int]) for H shared cross {
    tail hold() {
        l.with_lock(&self.m, |p: &mut Int| -> Unit {
            with u = B0[al, g, th] { let a = arena[u](); let r = alloc_ref(a, 3); () };
            *p = 2
        })
    }
    tail crit() { l.with_lock(&self.m, |p: &mut Int| -> Unit { *p = 1 }) }
}
handler B1[up: Alloc, h: H] for Alloc region up shared cross {
    tail alloc(ly: Layout) { h.crit(); up.alloc(ly) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], ly: Layout) { up.resize(m, ly) }
}
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc, h: H] for E shared cross {
    tail run() {
        par[th] i in 0..2 {
            if i == 0 {
                h.hold()
            } else {
                with u = B1[al, h] { let a = arena[u](); let r = alloc_ref(a, 3); () }
            }
        };
        7
    }
}
fn main[th: Threads, al: Alloc, l: Lock]() -> Int {
    with g = Cell(atomic(0)) { with h = Hh[l, al, g, th](mutex(0)) { with c = C[th, al, h] { c.run() } } }
}
