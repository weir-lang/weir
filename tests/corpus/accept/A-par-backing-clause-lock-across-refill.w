// corpus.md §5.K.52 A-par-backing-clause-lock-across-refill ✅ R-Par: one `par` branch holds a lock across an arena refill whose backing's `alloc` clause runs a `par`, while the other branch's refill runs a backing whose clause takes that lock; every schedule ends
// The first branch's refill hands over inside `B0`'s clause; the second branch's refill then blocks in `B1`'s clause on the lock the first releases only after its `alloc_ref` returns. Before decision 11410 each nested run was a Rust loop, the second above the first, so the first branch, back at its run's base, waited for the second's run to end (`NestedDone`) and 21 of 42 paths ended deadlocked; each run is now a `K::Nested` frame on its own thread's stack.
//~ EVERY value 7
effect G { tail op set(v: Int) -> Unit; }
handler Cell(n: Atomic[Int]) for G shared cross {
    tail set(v: Int) { atomic_store(&self.n, v, Relaxed) }
}
handler B0[up: Alloc, g: G, th: Threads] for Alloc region up shared cross {
    tail alloc(ly: Layout) { par[th] j in 0..2 { g.set(j) }; up.alloc(ly) }
    tail free(m: Mem[_]) { up.free(m) }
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
