// corpus.md §5.K.19 A-exec-task-local-across-park ✅ A task writes its local `v`, waits on the reactor and reads `v`, possibly on the other worker

// --- shared setup ---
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
// --- case ---
// the suspension's release and the resumer's acquire order the accesses (data-race monitor). Outcome value 3. (executor mutation pass; kills `Hb::release` → `()`)
//~ OUTCOME value 3
//~ EVERY value 3
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let hits = atomic(0);
    with ex = Pool[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit { let v = 1; v = v +% 2; ex.readable(1); let o = fetch_add(&hits, v, SeqCst); () });
        ex.spawn(|| -> Unit { () });
        ()
    };
    atomic_load(&hits, SeqCst)
}
