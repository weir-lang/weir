// corpus.md §5.K.52 A-par-backing-clause-above-ends-first ✅ R-Par: the first `par` branch's refill runs a backing whose `alloc` clause runs a `par` that hands over to the second branch, whose refill starts above it and ends first; the cell holds whichever store came last
// The runs end in the reverse of the order they started in, the one order a Rust loop per run allowed before decision 11410; the second branch's `5`, or the first's inner branches' `0` or `1`, is the cell's last store.
//~ OUTCOMES value 0 | value 1 | value 5
effect G { tail op set(v: Int) -> Unit; tail op get() -> Int; }
handler Cell(n: Atomic[Int]) for G shared cross {
    tail set(v: Int) { atomic_store(&self.n, v, Relaxed) }
    tail get() { atomic_load(&self.n, Relaxed) }
}
handler B0[up: Alloc, g: G, th: Threads] for Alloc region up shared cross {
    tail alloc(ly: Layout) { par[th] j in 0..2 { g.set(j) }; up.alloc(ly) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], ly: Layout) { up.resize(m, ly) }
}
handler B1[up: Alloc, g: G] for Alloc region up shared cross {
    tail alloc(ly: Layout) { g.set(5); up.alloc(ly) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], ly: Layout) { up.resize(m, ly) }
}
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc, g: G] for E shared cross {
    tail run() {
        par[th] i in 0..2 {
            if i == 0 {
                with u = B0[al, g, th] { let a = arena[u](); let r = alloc_ref(a, 3); () }
            } else {
                with u = B1[al, g] { let a = arena[u](); let r = alloc_ref(a, 3); () }
            }
        };
        g.get()
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with g = Cell(atomic(0)) { with c = C[th, al, g] { c.run() } }
}
