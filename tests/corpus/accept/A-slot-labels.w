// corpus.md §5.R.6 A-slot-labels ✅ A table's labels end a group of tasks (R-Device clause 14): the body takes label 7 (`slot_label`) and spawns two tasks, which take it; one parks under a key, the other yields. Ending label 7 (`slot_kill`) readies the parked one, and the scheduler cancels each continuation it takes whose label was ended (`slot_killed`): the parked task's `on_abort` adds 10, and the yielded task never adds its 1000. A task of label 0 parked under another key is woken and adds 1: 11, one outcome
// Decision 4513: `std::sim`'s `node` runs a node's code as a label of `net_world`'s table, so a crash ends every task the node started, as a process's death ends its threads (systems.md §21.12).
// --- shared setup ---
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    once op yield() -> Unit;
    tail op wake(w: Waker) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
    tail op enter(l: Int) -> Int;
    tail op end(back: Int, l: Int) -> Unit;
}
handler Group[lb: Loopback](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { if slot_killed(self.s) { cancel k } else { slot_park(self.s, w, k) } }
    once yield() cont k { slot_push_ready(self.s, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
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
//~ OUTCOMES value 11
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
        ex.wake(w)
    };
    atomic_load(&log, SeqCst)
}
