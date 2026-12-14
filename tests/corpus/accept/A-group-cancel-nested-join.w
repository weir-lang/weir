// corpus.md §5.R.9 A-group-cancel-nested-join ✅ R-Device clause 15: `slot_group_cancel` of an outer group reaches the inner group whose join a task of it has parked, and a join a task of a cancelled group parks later cancels its group, so the inner task parked on keys no one wakes ends whichever comes first and both joins return, where a `finally` with no sweep would otherwise drop a table holding it

// --- shared setup ---
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op cancel(g: &Group) -> Unit;
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    once op yield_now() -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail cancel(g: &Group) { slot_group_cancel(self.s, g) }
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { if slot_group_cancelled(self.s) { cancel k } else { slot_park(self.s, w, k) } }
    once yield_now() cont k { if slot_group_cancelled(self.s) { cancel k } else { slot_push_ready(self.s, k) } }
    finally {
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
        slot_drop(self.s)
    }
}
effect Fork {
    tail op fork(f: held fn() -> Unit) -> Unit;
    tail op cancel_scope() -> Unit;
}
handler Scope[t: Tasks portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    tail cancel_scope() { t.cancel(&self.g) }
    finally { t.join(&self.g); t.close(self.g) }
}
// --- case ---
// The outer task leaves its inner scope at once and waits in its join; the body yields twice and cancels the outer scope, before or after that join parks. The inner task parks twice on keys no one wakes: readied or cancelled at its first park, it is cancelled at its second, and never adds 100; the outer task adds 1 once its join returns. Value 1 on every path.
//~ OUTCOME value 1
//~ EVERY value 1
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        with s = Scope[t](t.open()) {
            s.fork(|| -> Unit {
                let w1 = t.waker();
                let w2 = t.waker();
                with s2 = Scope[t](t.open()) {
                    s2.fork(|| -> Unit { t.park(w1); t.park(w2); let o = fetch_add(&out, 100, SeqCst); () });
                    ()
                };
                let o = fetch_add(&out, 1, SeqCst);
                ()
            });
            t.yield_now();
            t.yield_now();
            s.cancel_scope()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
