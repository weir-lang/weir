// corpus.md §5.S.1 R-spawn-handle-pair-tuple ❌ R-Spawn: one handle handed at two region parameters of one tuple
// `rw<q, r>(x: Two<Ref[r] Node, Ref[q] Node>)` reads `x.a` in a cross-thread child while writing `x.b`; handed `(y, y)`, the position `Ref[r] Node` shows region `a`, which `q` is too. The base's exemption for an argument whose type names `q` somewhere let it through (R-Spawn clause 15). Unchecked: violation data-race.
//~ ERROR R-Spawn @44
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
fn rw<q: region, r: region>[th: Threads, al: Alloc](x: Two<Ref[r] Node, Ref[q] Node>) -> Unit {
    let c = x.a;
    let d = &*c;
    let h = x.b;
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = (*d).v; () });
        t.yield_now();
        h.v = 9
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    rw[th, al](Two<Ref[a] Node, Ref[a] Node> { a: y, b: y });
    y.v
}
