// corpus.md §5.L.5 R-held-guard-task-outlives-body ❌ R-Escape

// A `held` task a guard hands to the `Pool` borrows `x`, a local of the `with` body, and runs in `finally` after it: the guard's flow, where the task was pending, was a copy the abort path into the `Catch` did not take it from, so the body's end did not see it (decision 306; found by the unrestricted fuzzer run, `stmt-guard@move > stmt-guard@write` on R-held-loop-abort-inner).
//~ ERROR R-Escape @51
//~ UNCHECKED violation cont-capture
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}

handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { () }
    once readable(src: Int) cont k {
        let w = slot_new(self.s);
        slot_park(self.s, w, k)
    }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else { () }
            }
        };
        slot_drop(self.s)
    }
}

struct B: forget {
    v: Int,
}

handler Catch for Throw {
    raise throw(m: Str) { 0 }
}

fn main[th: Threads, al: Alloc]() -> Int {
    with ex = Pool[th](slots[al]()) {
        let x = B { v: 1 };
        let n = with c = Catch {
            loop {
                c.throw("stop") on_abort {
                    ex.spawn(|| -> Unit {
                        let r = &x;
                        event("ran")
                    });
                };
            }
        };
        ()
    };
    0
}
