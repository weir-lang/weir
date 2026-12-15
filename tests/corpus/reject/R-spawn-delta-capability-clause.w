// corpus.md §5.S.1 R-spawn-delta-capability-clause ❌ R-Spawn: a handler's Δ_inst capability hands its clause a view into the region the handler is instantiated to write
// `C<q>[gt: Get<&Node>](y: Ref[q] Node)`'s clause calls `mid` with `self.y` and `gt`, whose `val()` result `mid` reads in a cross-thread child while writing `q`. The clause sees `gt`'s result apart from `q`; the `with` of `C[s]` hands it `s`, whose state views `y`'s node, the region `a` that `q` is (R-Spawn clause 15). Unchecked: violation data-race.
//~ ERROR R-Spawn @55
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
effect Run { tail op run() -> Unit; }
handler C<q: region>[gt: Get<&Node>, th: Threads, al: Alloc](y: Ref[q] Node) for Run {
    tail run() { mid<&Node>[gt, th, al](self.y, |n: &Node| -> Int { (*n).v }) }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { with c = C[s, th, al](y) { c.run() } };
    y.v
}
