// corpus.md §5.S.1 R-spawn-made-type-param-value ❌ R-Spawn: a generic caller makes a value of its own type parameter from a view into the written region and hands it beside the writer
// `mid<q, V>` makes `c: V` by performing `mk(&*y)` on a `shared` handler of `Mk<&Node>`, then hands `c` and `y` to `rw`, which reads `c` in a cross-thread child while writing `q`'s node. The `V` position is `mid`'s own type parameter, and `c` was made here, so its origins' region `q` counts there (R-Spawn clause 15). Unchecked: violation data-race.
//~ ERROR R-Spawn @41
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
effect Mk<V> { tail op mk(s: &Node) -> V; }
handler View for Mk<&Node> shared { tail mk(s: &Node) { s } }
fn rw<q: region, V: forget copy portable>[th: Threads, al: Alloc](c: V, h: Ref[q] Node, g: fn(V) -> Int portable) -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = g(c); () });
        t.yield_now();
        h.v = 9
    }
}
fn mid<q: region, V: forget copy portable>[th: Threads, al: Alloc, m: Mk<V>](y: Ref[q] Node, g: fn(V) -> Int portable) -> Unit {
    let c = m.mk(&*y);
    rw<V>[th, al](c, y, g)
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with v = View { mid<&Node>[th, al, v](y, |s: &Node| -> Int { (*s).v }) };
    y.v
}
