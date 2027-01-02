// corpus.md §5.D.1 R-spawn-delta-holder-later ❌ R-Spawn: `S` is installed over `&m` while the payload of `m` borrows arena `b`; inside `C`'s `with`, which hands `s` beside region `a`, a lock re-points the payload into `a` before `c.run()` spawns a reader of `s` beside a write of `y`'s node
// The instance reaches the mutex's holder, which can hold a borrow, so it may come to reach any region bound where it is supplied: at `C`'s `with` it is judged as reaching `a` (R-Store clause 14, R-Spawn clause 15; decision 14879).
//~ ERROR R-Spawn @51
//~ UNCHECKED violation data-race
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
effect Vis { tail op visit(f: fn(&Node) -> Int within edges {} portable) -> Int; }
handler S[l: Lock](m: &Mutex[&Node]) for Vis shared {
    tail visit(f: fn(&Node) -> Int within edges {} portable) { l.with_lock(self.m, |c: &mut &Node| -> Int { (**c).v }) }
}
fn rw<q: region>[gt: Vis shared, th: Threads, al: Alloc](h: Ref[q] Node) -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = gt.visit(|n: &Node| -> Int { (*n).v }); () });
        t.yield_now();
        h.v = 9
    }
}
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
        with c = C[s, th, al](y) {
            l.with_lock(&m, |p: &mut &Node| -> Unit { *p = &*y });
            c.run()
        }
    };
    destroy m;
    y.v
}
