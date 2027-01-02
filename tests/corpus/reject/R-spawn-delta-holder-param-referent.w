// corpus.md §5.K R-spawn-delta-holder-param-referent ❌ R-Spawn: R-spawn-delta-holder-later with the instance built inside a helper over a parameter's `&Mutex[&Node]`, so the holder is reached through the parameter's referent
// (kills `src/check/calls.rs: delete match arm (LocalKind::Referent, Ty::Borrow(_, t, _)) in Checker<'p>::open_holder`; decision 15325, review of round r15312) A parameter's referent typed `&Mutex[…]` is an open holder (R-Store clause 14), so `C`'s instance reaches every region bound where it is supplied. The program does not race on any explored path: the rejection is conservative, as the holder's identity is not known past the parameter. Static only.
//~ ERROR R-Spawn @48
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
// --- helper: the instance over a parameter's `&Mutex`
fn helper[th: Threads, al: Alloc, l: Lock](m: &Mutex[&Node]) -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S[l](m) {
        with c = C[s, th, al](y) {
            c.run()
        }
    };
    y.v
}
fn main[th: Threads, al: Alloc, l: Lock]() -> Int {
    let b = arena[al]();
    let z = alloc_ref(b, Node { v: 2 });
    let m = mutex(&*z);
    let r = helper[th, al, l](&m);
    destroy m;
    r
}
