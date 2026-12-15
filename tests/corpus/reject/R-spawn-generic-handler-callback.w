// corpus.md §5.S.1 R-spawn-generic-handler-callback ❌ R-Spawn: a handler generic over `A`, whose op hands its clause a callback over `&A`, installed over a view into the region `A` is fixed to reach
// Decision 14634's F4 in Core W: `H<A: forget portable owned>(v: &Node)`'s clause forks a reader of `self.v` and calls the op's callback `w: fn(&A)` on its argument. Checked once, generic in `A`, the clause sees `self.v` apart from the storage behind `A`'s values, which `w` writes; the `with` fixes `A` at `Ref[a] Node` and its field views `y`'s node in `a` (R-Spawn clauses 15, 25). This run reads after the write (Exec runs its body before any task, and a `yield_now` there would be R-Migrate under the `strict` handler holding `w`); the surface form races.
//~ ERROR R-Spawn @45
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
struct Node: forget copy { v: Int }
effect Go<A> { once op go(x: A, w: fn(&A) -> Unit within edges {S}) -> Unit; }
handler H<A: forget portable owned>[th: Threads, al: Alloc](v: &Node) for Go<A> shared {
    once go(x: A, w: fn(&A) -> Unit within edges {S}) cont k {
        let c = self.v;
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { let n = (*c).v; () });
            
            w(&x);
            forget x
        };
        resume k(())
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with g = H<Ref[a] Node>[th, al](&*y) { g.go(y, |h: &Ref[a] Node| -> Unit { let p = *h; p.v = 9 }) };
    y.v
}
