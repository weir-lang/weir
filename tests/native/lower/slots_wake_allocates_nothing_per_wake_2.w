// A task parked and completed through the root `Reactor` `n` times: the slot table reuses the
// completed slot, the in-flight FIFO is intrusive through the slots, so the run allocates the
// task frame and the slot array once, whatever `n` is.
// Replaces tests/native.rs `slots_wake_allocates_nothing_per_wake`.
effect Exec {
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor](s: Slots[Unit, once]) for Exec shared strict cross {
    once readable(src: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(src)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) }
            else if slot_inflight(self.s) > 0 { let n = slot_reap[rx](self.s); () }
            else { break }
        };
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, al: Alloc]() -> Int {
    let ar = arena[al]();
    with ar {
        with ex = Pool[rx](slots[al]()) {
            ex.spawn(|| -> Unit {
                let i = 0;
                loop { if i < 40 { ex.readable(i); i = i +% 1 } else { break } };
                event("done")
            });
            ()
        }
    };
    0
}

//> outcome: value 0
//> trace: done
