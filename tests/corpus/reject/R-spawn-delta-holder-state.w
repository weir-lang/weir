// corpus.md §5.D.1 R-spawn-delta-holder-state ❌ R-Spawn, R-HandOut: R-spawn-delta-holder-later with the mutex moved into handler `Hold`'s state at its `with`, `S` installed over the `&Mutex` its op lends
// The instance reaches the mutex's holder node through `Hold`'s state, which no type says holds a mutex, so it is judged as reaching every region bound at `C`'s `with` (`open_holder`, R-Store clause 14; decisions 14879, 15316). `Hold`'s lending of its mutex field is R-HandOut. Data-race monitor.
//~ ERROR R-HandOut @47
//~ ERROR R-Spawn @56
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
effect Get { tail op get() -> &Mutex[&Node]; }
handler Hold(m: Mutex[&Node]) for Get { tail get() { &self.m } }
fn main[th: Threads, al: Alloc, l: Lock]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let z = alloc_ref(b, Node { v: 2 });
    with o = Hold(mutex(&*z)) {
        let mr = o.get();
        with s = S[l](mr) {
            with c = C[s, th, al](y) {
                l.with_lock(mr, |p: &mut &Node| -> Unit { *p = &*y });
                c.run()
            }
        }
    };
    y.v
}
