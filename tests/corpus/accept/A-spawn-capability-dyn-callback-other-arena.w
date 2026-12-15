// corpus.md §5.S.1 A-spawn-capability-dyn-callback-other-arena ✅ R-Spawn: a supplied capability whose op's `dyn` box is called with a view of another arena (value 9)
// Control of R-spawn-capability-dyn-callback: `S` views `z`'s node in arena `b`, while `rw` writes `y`'s in `a` (R-Spawn clause 25).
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
    let b = arena[al]();
    let z = alloc_ref(b, Node { v: 2 });
    with s = S(&*z) { rw[s, th, al, fr](y) };
    y.v
}
