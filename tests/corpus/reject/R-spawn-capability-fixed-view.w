// corpus.md §5.S.1 R-spawn-capability-fixed-view ❌ R-Spawn: a supplied capability fixes a generic callee's type parameter at a view into the region it writes
// `main` installs `S(&*y) for Get<&Node> shared` and supplies it to `mid<q, V>[gt: Get<V>]`, which builds `Two { a: y, b: gt.val() }` and hands it to `rw`, which reads the `V` in a cross-thread child while writing `q`'s node. `gt`'s op result `V`, instantiated `&Node`, does not name `q`, so what `s`'s state reaches (region `a`) counts there (R-Spawn clause 15). Unchecked: violation data-race.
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
    with s = S(&*y) { mid<&Node>[s, th, al](y, |n: &Node| -> Int { (*n).v }) };
    y.v
}
