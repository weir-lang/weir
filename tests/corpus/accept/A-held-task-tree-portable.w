// corpus.md §5.K.193 A-held-task-tree-portable ✅ R-Migrate: a tree of tasks through a `cross` `Pool`: `node` spawns two tasks and returns, each calling `node` again; the held tasks are no non-portable suspension state
// Decision 1921 (decision 1900's `shallow_portable`): a held task, a child no later point starts, is portable: R-Spawn checked its captures at the hand-off.
//~ OUTCOME value 0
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
fn node[ex: Exec](d: Int) -> Unit {
    if d > 0 {
        ex.spawn(|| -> Unit { node[ex](d -% 1) });
        ex.spawn(|| -> Unit { node[ex](d -% 1) })
    } else { () }
}
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with ex = Pool[rx, th](slots[al]()) { ex.spawn(|| -> Unit { node[ex](2) }) };
    0
}
