// corpus.md §5.R.9 A-group-cancel ✅ R-Device clause 15: a forwarding handler's `finally` cancels its group before it joins (`slot_group_cancel`), and the executor's `park` clause cancels a task of a cancelled group (`slot_group_cancelled`), so a task parked on a key no one wakes ends and the join returns

// --- shared setup ---
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op cancel(g: &Group) -> Unit;
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail cancel(g: &Group) { slot_group_cancel(self.s, g) }
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { if slot_group_cancelled(self.s) { cancel k } else { slot_park(self.s, w, k) } }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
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
            if slot_joined_parked(self.s) {
                let k = slot_take_joined_parked(self.s);
                cancel k
            } else if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
effect Fork {
    tail op fork(f: held fn() -> Unit) -> Unit;
}
handler Scope[t: Tasks portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    finally { t.cancel(&self.g); t.join(&self.g); t.close(self.g) }
}
// --- case ---
// What an executor's `stop()` does to one scope's tasks: the first task's `park` sees its group cancelled (or is readied by the cancel and sees it at its next `park`) and is cancelled; the second runs. Value 1 on every path.
//~ OUTCOME value 1
//~ EVERY value 1
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        with s = Scope[t](t.open()) {
            let w1 = t.waker();
            let w2 = t.waker();
            s.fork(|| -> Unit { t.park(w1); t.park(w2); let o = fetch_add(&out, 100, SeqCst); () });
            s.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
