// corpus.md §5.K.22 R-held-loop-abort-own ❌ R-Escape

// --- shared setup ---
// --- shared setup ---
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
    raise op stop() -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once readable(src: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(src)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    raise stop() { () }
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
// --- case ---
// The loop's only way out is `ex.stop()`, a `raise` clause of the `Pool` itself, before the task an earlier iteration spawned; the guard on that path destroys `y`, which the task borrows. The abort to the task's own `with` still holds the task, which `finally` runs after `y` is gone (decision 284). Object-liveness monitor.
//~ ERROR R-Escape @64
//~ UNCHECKED violation object-liveness
struct B: forget { v: Int }
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Unit {
    let y = B { v: 1 };
    with ex = Pool[rx, th](slots[al]()) {
        let i = 0;
        {
            loop {
                if i == 2 { ex.stop() } else { () };
                ex.spawn(|| -> Unit { let r = &y; let v = r.v; event("ran") });
                i = i +% 1;
            }
        } on_abort {
            destroy y
        }
    }
}
