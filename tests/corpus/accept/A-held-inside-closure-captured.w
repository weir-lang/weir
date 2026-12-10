// corpus.md §5.K.192 A-held-inside-closure-captured ✅ R-Bound: A-held-inside-borrow-param with `start` called inside a closure of `relay`, whose own bound says `ex` is inside `l`
// Decision 1920's survivor `!c.inside.is_empty()` → `c.inside.is_empty()` in `check_closure`: a captured capability's `inside` nodes are taken into the closure, renumbered as its other captures are. Under the mutant they kept the enclosing code's numbering, so inside `f` the bound named the node of `q`, not `*l`, and `start[ex](l)` was R-Bound. Value 5.
//~ OUTCOME value 5
//~ TRACE read
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once readable(src: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(src)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    let n = slot_reap[rx](self.s);
                    ()
                } else {
                    break
                }
            }
        };
        loop {
            if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
effect Clk { tail op tick() -> Unit; }
handler Ticker for Clk shared { tail tick() { event("tick") } }
struct B: forget { v: Int }
pub fn start[ex: Exec migrates cross inside(l)](l: &B) -> Unit {
    ex.spawn(|| -> Unit { let v = l.v; event("read") })
}
fn relay[ex: Exec migrates cross inside(l)](k: Int, l: &B) -> Unit {
    let q = B { v: 2 };
    let f = || -> Unit { start[ex](l) };
    f()
}
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let b = B { v: 5 };
    with ex = Pool[rx, th](slots[al]()) { relay[ex](3, &b) };
    b.v
}
