// corpus.md §5.S.1 R-spawn-generic-handler-canon-other-param ❌ R-Spawn: a handler generic over `A` whose other parameter's `canon(Apply<A>)` bound resolves a writer through `A`'s values, installed over a view into the region `A` is fixed to reach
// `H<A, B: canon(Apply<A>)>(v: &Node, b: B)`'s clause forks a reader of `self.v`, yields, and runs `canon Apply<B, A>`, whose clause writes through `x: A`. Checked once, generic in `A`, it sees `self.v` apart from `A`'s storage; the `with` fixes `A` at `Ref[a] Node` while its field views `y`'s node in `a` (R-Spawn clauses 15, 25). No declaration of `A` itself shows the write, so each type parameter is taken as written (decision 14878). Unchecked: violation data-race.
//~ ERROR R-Spawn @51
//~ UNCHECKED violation data-race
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
struct Wr: forget copy { z: Int }
effect Apply<Self_, K> { tail op apply(__self: &Self_, k: &K) -> Unit row {}; }
handler ApWr for Apply<Wr, Ref[_] Node> { tail apply(__self: &Wr, k: &Ref[_] Node) { let p = *k; p.v = 9 } }
canon Apply<Wr, Ref[_] Node> = ApWr;
effect Go<A> { once op go(x: A) -> Unit; }
handler H<A: forget portable, B: forget copy portable canon(Apply<A>)>[th: Threads, al: Alloc](v: &Node, b: B) for Go<A> shared {
    once go(x: A) cont k {
        let c = self.v;
        let b = self.b;
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { let n = (*c).v; () });
            t.yield_now();
            with ap = canon Apply<B, A> { ap.apply(&b, &x) }
        };
        forget x;
        resume k(())
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with g = H<Ref[a] Node, Wr>[th, al](&*y, Wr { z: 0 }) { g.go(y) };
    y.v
}
