// corpus.md §5.S.1 R-spawn-capability-dyn-callback ❌ R-Spawn: a supplied capability's op takes a `dyn` box, which its clause calls with a view into the region the callee writes
// `Vis`'s op `visit(f: &Box[_] dyn fn(&Node) -> Int)`: `rw[gt]` performs it in a cross-thread child with a `dyn` box while writing `q`'s node, and `S`'s clause calls the box with `self.v`. The box's parameter `&Node` does not name `q`, so what `s`'s state reaches (region `a`) counts there (R-Spawn clauses 15, 25). Unchecked: violation data-race.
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
effect Vis { tail op visit(f: &Box[_] dyn fn(&Node) -> Int) -> Int; }
handler S(v: &Node) for Vis shared {
    tail visit(f: &Box[_] dyn fn(&Node) -> Int) { f(self.v) }
}
fn rw<q: region>[gt: Vis shared, th: Threads, al: Alloc, fr: Free](h: Ref[q] Node) -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let d = dyn[al] |n: &Node| -> Int { (*n).v }; let k = gt.visit(&d); destroy[fr] d; () });
        t.yield_now();
        h.v = 9
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { rw[s, th, al, fr](y) };
    y.v
}
