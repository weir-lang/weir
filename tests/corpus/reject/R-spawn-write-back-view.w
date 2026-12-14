// corpus.md §5.S.1 R-spawn-write-back-view ❌ R-Spawn: a borrow redirected into the written region by a write-back, handed beside its handle
// `put(&y, &mut v)` points `v` into `y`'s node; `rw((v, y))` then reads `*v` in a cross-thread child while writing through `y`. The `&Node` position names no region, and the argument's origins reach `y`, region `a` (R-Spawn clause 15). Unchecked: violation data-race.
//~ ERROR R-Spawn @47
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
fn put<r: region>(h: &Ref[r] Node, out: &mut &Node) -> Unit { *out = &**h }
fn rw<q: region>[th: Threads, al: Alloc](x: Two<&Node, Ref[q] Node>) -> Unit {
    let c = x.a;
    let h = x.b;
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = (*c).v; () });
        t.yield_now();
        h.v = 9
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let k = Node { v: 0 };
    let v = &k;
    put(&y, &mut v);
    rw[th, al](Two<&Node, Ref[a] Node> { a: v, b: y });
    y.v
}
