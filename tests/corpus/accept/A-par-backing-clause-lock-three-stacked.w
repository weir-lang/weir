// corpus.md §5.K.52 A-par-backing-clause-lock-three-stacked ✅ R-Par: A-par-backing-clause-lock-across-refill with two branches whose refills block on the held lock, three threads' allocator clauses open at once
// Before decision 11410 the first branch's run, below the other two on the Rust stack, could not end before them: 68 of 224 paths ended deadlocked.
//~ EVERY value 7
handler B0[up: Alloc, th: Threads] for Alloc region up shared cross {
    tail alloc(ly: Layout) { par[th] j in 0..2 { () }; up.alloc(ly) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], ly: Layout) { up.resize(m, ly) }
}
effect H { tail op hold() -> Unit; tail op crit() -> Unit; }
handler Hh[l: Lock, al: Alloc, th: Threads](m: Mutex[Int]) for H shared cross {
    tail hold() {
        l.with_lock(&self.m, |p: &mut Int| -> Unit {
            with u = B0[al, th] { let a = arena[u](); let r = alloc_ref(a, 3); () };
            *p = 2
        })
    }
    tail crit() { l.with_lock(&self.m, |p: &mut Int| -> Unit { *p = *p +% 1 }) }
}
handler B1[up: Alloc, h: H] for Alloc region up shared cross {
    tail alloc(ly: Layout) { h.crit(); up.alloc(ly) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], ly: Layout) { up.resize(m, ly) }
}
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc, h: H] for E shared cross {
    tail run() {
        par[th] i in 0..3 {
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
    with h = Hh[l, al, th](mutex(0)) { with c = C[th, al, h] { c.run() } }
}
