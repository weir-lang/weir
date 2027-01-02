// corpus.md §5.K R-spawn-delta-holder-relay ❌ R-Spawn: R-spawn-delta-holder-later with a fieldless relay `S2` over the instance holding the mutex, serving a copy `Vis0` of the effect, handed to `C`
// An instance's reach is widened by node, through the relay's Δ_inst instance to the holder, never by its handler's field types, which here have none (R-Store clause 14, R-Spawn clause 15; decision 14879; DesignReview's f02). Data-race monitor.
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
struct Node: forget copy { v: Int }
struct Two<A, B>: forget copy { a: A, b: B }
effect Vis0 { tail op visit(f: fn(&Node) -> Int within edges {} portable) -> Int; }
effect Vis { tail op visit(f: fn(&Node) -> Int within edges {} portable) -> Int; }
handler S[l: Lock](m: &Mutex[&Node]) for Vis0 shared {
    tail visit(f: fn(&Node) -> Int within edges {} portable) { l.with_lock(self.m, |c: &mut &Node| -> Int { (**c).v }) }
}
fn rw<q: region>[gt: Vis shared, th: Threads, al: Alloc](h: Ref[q] Node) -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = gt.visit(|n: &Node| -> Int { (*n).v }); () });
        t.yield_now();
        h.v = 9
    }
}
handler S2[g: Vis0 shared] for Vis shared { tail visit(f: fn(&Node) -> Int within edges {} portable) { g.visit(|n: &Node| -> Int { (*n).v }) } }
effect Run { tail op run() -> Unit; }
handler C<q: region>[gt: Vis shared, th: Threads, al: Alloc](y: Ref[q] Node) for Run {
    tail run() { rw[gt, th, al](self.y) }
}
fn main[th: Threads, al: Alloc, l: Lock]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let z = alloc_ref(b, Node { v: 2 });
    let m = mutex(&*z);
    with s = S[l](&m) {
        with s2 = S2[s] {
        with c = C[s2, th, al](y) {
            l.with_lock(&m, |p: &mut &Node| -> Unit { *p = &*y });
            c.run()
        }
        }
    };
    destroy m;
    y.v
}
