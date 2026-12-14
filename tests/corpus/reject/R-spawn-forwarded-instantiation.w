// corpus.md §5.S.1 R-spawn-forwarded-instantiation ❌ R-Spawn: a generic forwarder is accepted, and its call instantiating a view into the written region is refused
// `mid<q, V>` only forwards `x: Two<Ref[q] Node, V>` to `rw`, which reads the `V` in a cross-thread child while writing `q`'s node; `mid` hands `rw` its own `type V` and is accepted. `main` instantiates `V` at `&Node` with a view of `y`'s node, region `a` at `q`, so the `V` part hands what `q` is instantiated at (R-Spawn clause 15). Unchecked: violation data-race.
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
fn rw<q: region, V: forget copy portable>[th: Threads, al: Alloc](x: Two<Ref[q] Node, V>, g: fn(V) -> Int portable) -> Unit {
    let c = x.b;
    let h = x.a;
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = g(c); () });
        t.yield_now();
        h.v = 9
    }
}
fn mid<q: region, V: forget copy portable>[th: Threads, al: Alloc](x: Two<Ref[q] Node, V>, g: fn(V) -> Int portable) -> Unit { rw<V>[th, al](x, g) }
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    mid<&Node>[th, al](Two<Ref[a] Node, &Node> { a: y, b: &*y }, |s: &Node| -> Int { (*s).v });
    y.v
}
