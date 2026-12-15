// corpus.md §5.R.9 A-group-cancel-submit-after ✅ R-Device clause 16: a task of a cancelled group that submits after the cancel has its own op asked to cancel, and no other: the other group's sleep always completes and adds 10, the cancelled task's adds 1 only where its sleep completes before the device takes the cancel (decision 14671)

// --- shared setup ---
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    once op sleep(d: Int) -> Unit;
    tail op cancel_group(g: &Group) -> Unit;
}
handler Exec[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    once sleep(d: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(d)) }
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
}
handler Scope[t: Tasks portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    finally { t.join(&self.g); t.close(self.g) }
}
handler Cancelling[t: Tasks portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    finally { t.cancel_group(&self.g); t.join(&self.g); t.close(self.g) }
}
// --- case ---
// The inner scope cancels its group before its task first runs; the worker then runs the outer task, whose sleep is in flight, then the inner one, whose sleep's submit asks only its own op to cancel. Value 11 where the inner sleep completes, 10 where the cancel wins; 1 never. Pins that the submit's cancel request names the submitted op alone: asked of every op but its own, it cancels the outer sleep and spares the inner, value 1.
//~ OUTCOME value 11
//~ OUTCOMES value 10 | value 11
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[rx, th](slots[al]()) {
        with s2 = Scope[t](t.open()) {
            s2.fork(|| -> Unit { t.sleep(5); let o = fetch_add(&out, 10, SeqCst); () });
            with s1 = Cancelling[t](t.open()) {
                s1.fork(|| -> Unit { t.sleep(5); let o = fetch_add(&out, 1, SeqCst); () });
                ()
            };
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
