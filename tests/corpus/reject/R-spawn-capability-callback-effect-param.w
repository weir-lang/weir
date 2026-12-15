// corpus.md §5.S.1 R-spawn-capability-callback-effect-param ❌ R-Spawn: a supplied capability's op callback, typed through an effect type parameter, is handed a view into the region its callee writes
// `Vis<F>`'s op `visit(f: F)` at `F = fn(&Node) -> Int portable`: `rw[gt]` performs `gt.visit` in a cross-thread child while writing `q`'s node, and `S`'s clause calls the callback with `self.v`. The callback's parameter `&Node`, read under the capability's effect arguments, does not name `q`, so what `s`'s state reaches (region `a`) counts there (R-Spawn clauses 15, 25). Unchecked: violation data-race.
//~ ERROR R-Spawn @45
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
struct Two<A, B>: forget copy { a: A, b: B }
effect Vis<F> { tail op visit(f: F) -> Int; }
handler S(v: &Node) for Vis<fn(&Node) -> Int portable> shared {
    tail visit(f: fn(&Node) -> Int portable) { f(self.v) }
}
fn rw<q: region>[gt: Vis<fn(&Node) -> Int portable> shared, th: Threads, al: Alloc](h: Ref[q] Node) -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = gt.visit(|n: &Node| -> Int { (*n).v }); () });
        t.yield_now();
        h.v = 9
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { rw[s, th, al](y) };
    y.v
}
