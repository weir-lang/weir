// corpus.md §5.K.196 A-mut-gate-slot-kill-other-label-parked ✅ R-Device clause 14: A-slot-labels with `wake` answering `slot_wake`'s `Bool`: ending label 7 readies only the continuations parked under it, so the label-0 task parked under `w` is still parked when `wake(w)` wakes it (`true`, adds 10000): 10011, one outcome
// (kills `src/interp/slots.rs:385:49: replace match guard self.conts[c].label == l with true in M<'a, 'p, 't>::slot_op`, as of 84896eb4 (line 392 since), under which `slot_kill` readied the label-0 task too and `wake(w)` found its key used: 11)
// --- shared setup ---
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    once op yield() -> Unit;
    tail op wake(w: Waker) -> Bool;
    tail op spawn(f: held fn() -> Unit) -> Unit;
    tail op enter(l: Int) -> Int;
    tail op end(back: Int, l: Int) -> Unit;
}
handler Group[lb: Loopback](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { if slot_killed(self.s) { cancel k } else { slot_park(self.s, w, k) } }
    once yield() cont k { slot_push_ready(self.s, k) }
    tail wake(w: Waker) { slot_wake(self.s, w) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    tail enter(l: Int) { slot_label(self.s, l) }
    tail end(back: Int, l: Int) {
        let mine = slot_label(self.s, back);
        slot_kill[lb](self.s, l)
    }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                if slot_killed(self.s) { cancel k } else { resume k(()) };
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
//~ OUTCOMES value 10011
fn main[lb: Loopback, al: Alloc]() -> Int {
    let log = atomic(0);
    with ex = Group[lb](slots[al]()) {
        let w = ex.waker();
        ex.spawn(|| -> Unit {
            ex.park(w);
            let a = fetch_add(&log, 1, SeqCst);
            ()
        });
        let old = ex.enter(7);
        let v = ex.waker();
        ex.spawn(|| -> Unit {
            let p = ex.park(v) on_abort { let a = fetch_add(&log, 10, SeqCst); () };
            let a = fetch_add(&log, 100, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            ex.yield();
            let a = fetch_add(&log, 1000, SeqCst);
            ()
        });
        ex.yield();
        ex.end(old, 7);
        if ex.wake(w) { let a = fetch_add(&log, 10000, SeqCst); () } else { () }
    };
    atomic_load(&log, SeqCst)
}
