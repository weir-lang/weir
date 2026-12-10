// corpus.md §5.K.52 A-par-backing-clause-preempted ✅ R-Par: one `par` branch refills an arena from a backing whose `alloc` clause stores 1 then 0 into a shared cell while the other copies the cell out; a schedule preempting the clause between its stores shows the 1
// The refill runs `Up`'s `alloc` above a `K::Nested` frame (decision 11410); since decision 10840 a scheduling point inside it may preempt as anywhere. Before it, `yield_point` offered no preemption while a nested run was open, so `weir explore` reported only value 0, the schedules where the clause ran whole.
//~ OUTCOMES value 0 | value 1
effect G { tail op set(v: Int) -> Unit; tail op get() -> Int; }
handler Cell(n: Atomic[Int]) for G shared cross {
    tail set(v: Int) { atomic_store(&self.n, v, Relaxed) }
    tail get() { atomic_load(&self.n, Relaxed) }
}
handler Up[up: Alloc, g: G] for Alloc region up {
    tail alloc(l: Layout) { g.set(1); g.set(0); up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc, g: G, s: G] for E shared cross {
    tail run() {
        par[th] i in 0..2 {
            if i == 0 {
                with u = Up[al, g] {
                    let a = arena[u]();
                    let r = alloc_ref(a, 3);
                    ()
                }
            } else {
                s.set(g.get())
            }
        };
        s.get()
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with g = Cell(atomic(0)) { with s = Cell(atomic(0)) { with c = C[th, al, g, s] { c.run() } } }
}
