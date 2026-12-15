// corpus.md §5.S.1 A-spawn-capability-fixed-view-other-arena ✅ R-Spawn: a supplied capability's state viewing another arena than the one its callee writes (value 9)
// Control of R-spawn-capability-fixed-view: `S` is installed over a view of `z`'s node in arena `b`, while `mid` writes `y`'s in `a`, so `gt.val()` hands `rw` nothing it writes (R-Spawn clause 15).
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
effect Get<V> { tail op val() -> V; }
handler S(v: &Node) for Get<&Node> shared {
    tail val() { self.v }
}
fn rw<q: region, V: forget copy portable>[th: Threads, al: Alloc](x: Two<Ref[q] Node, V>, g: fn(V) -> Int portable) -> Unit {
    let c = x.b;
    let h = x.a;
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = g(c); () });
        t.yield_now();
        h.v = 9
    }
}
fn mid<q: region, V: forget copy portable>[gt: Get<V>, th: Threads, al: Alloc](y: Ref[q] Node, g: fn(V) -> Int portable) -> Unit {
    let x = Two<Ref[q] Node, V> { a: y, b: gt.val() };
    rw<V>[th, al](x, g)
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let b = arena[al]();
    let z = alloc_ref(b, Node { v: 2 });
    with s = S(&*z) { mid<&Node>[s, th, al](y, |n: &Node| -> Int { (*n).v }) };
    y.v
}
