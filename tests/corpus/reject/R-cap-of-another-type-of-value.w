// corpus.md §5.K.208 R-cap-of-another-type-of-value ❌ W-Cap: the clause of `C` hands on `gt`, a `Get<&mut Node>`, where `mid<&Node>` takes a `Get<&Node>`, and `main` gives `C` the latter
// Found by breaking the self-hosted check: without what `Use::instance` (fix.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR W-Cap @33
//~ ERROR W-Cap @38
//~ UNCHECKED violation region-identity
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {}
        };}
}
struct Node: forget copy { v: Int }
struct Two<A, B>: forget copy { a: A, b: B }
effect Get<V> { tail op val() -> V; }
handler S(v: &Node) for Get<&Node> shared {
    tail val() { self.v }
}
fn rw<q: region, V: forget copy portable>[th: Threads, al: Alloc](x: Two<Ref[q] Node, V>, g: fn(V) -> Int portable) -> Unit {
    with t = Exec[th](slots[al]()) {}
}
fn mid<q: region, V: forget copy portable>[gt: Get<V>, th: Threads, al: Alloc](y: Ref[q] Node, g: fn(V) -> Int portable) -> Unit {
    let x = Two<Ref[q] Node, V> { a: y, b: gt.val() };
    rw<V>[th, al](x, g)
}
effect Run { tail op run() -> Unit; }
handler C[gt: Get<&mut Node>, th: Threads, al: Alloc](y: Ref[_] Node) for Run {
    tail run() { mid<&Node>[gt, th, al](self.y, 0) }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { with c = C[s, th, al](y) {} }; 0}
