// corpus.md §5.R.9 A-group-cancel-inflight-op ✅ R-Device clause 15: `slot_group_cancel` asks the device to cancel the operations in flight of the group's tasks and of no other group's: the other group's sleeping task always wakes and adds 10, and the cancelled group's adds 1 only where its sleep completes before the device takes the cancel

// --- shared setup ---
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    once op sleep(d: Int) -> Unit;
    once op yield_now() -> Unit;
    tail op cancel_group(g: &Group) -> Unit;
}
handler Exec[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    once sleep(d: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(d)) }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail cancel_group(g: &Group) { slot_group_cancel(self.s, g) }
    finally {
        loop {
            par[th] i in 0..1 {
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
    tail op stop() -> Unit;
}
handler Scope[t: Tasks portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    tail stop() { t.cancel_group(&self.g) }
    finally { t.join(&self.g); t.close(self.g) }
}
// --- case ---
// The batch's kill program for `slot_group_cancel`'s in-flight sweep (decision 12990). One worker runs both sleepers, which submit, then the inner scope's second task, which cancels its group with both sleeps in flight; the reap then completes the outer sleep, and the inner one or its cancel, as the device chooses. Value 11 where the completion wins, 10 where the cancel does; 1 never.
//~ OUTCOME value 11
//~ OUTCOMES value 10 | value 11
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[rx, th](slots[al]()) {
        with s2 = Scope[t](t.open()) {
            s2.fork(|| -> Unit { t.sleep(5); let o = fetch_add(&out, 10, SeqCst); () });
            with s1 = Scope[t](t.open()) {
                s1.fork(|| -> Unit { t.sleep(5); let o = fetch_add(&out, 1, SeqCst); () });
                s1.fork(|| -> Unit { t.yield_now(); s1.stop() });
                ()
            };
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
