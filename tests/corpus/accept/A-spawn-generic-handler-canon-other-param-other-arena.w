// corpus.md §5.S.1 A-spawn-generic-handler-canon-other-param-other-arena ✅ R-Spawn: a handler generic over `A` with a canonical writer through `A`'s values, its field viewing another arena than the one `A` reaches (value 9)
// Control of R-spawn-generic-handler-canon-other-param: `H`'s field views `z`'s node in arena `b`, while `A` is fixed at a handle into `a` (R-Spawn clause 25).
//~ OUTCOME value 9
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
    let b = arena[al]();
    let z = alloc_ref(b, Node { v: 2 });
    with g = H<Ref[a] Node, Wr>[th, al](&*z, Wr { z: 0 }) { g.go(y) };
    y.v
}
