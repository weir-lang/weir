// corpus.md §5.R.1 A-exec-shared-atomic ✅ A `shared` `Counter(n: Atomic[Int])` ticked by two tasks with `fetch_add`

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
// its token is portable (R-SharedState). Value 0 on every path. As R-exec-shared-plain-write with `n: Atomic[Int]`: `Counter`'s state changes only through `fetch_add`, so its token is portable.
//~ OUTCOME value 0
//~ EVERY value 0
effect Tick { tail op tick() -> Unit; }
handler Counter(n: Atomic[Int]) for Tick shared { tail tick() { let o = fetch_add(&self.n, 1, SeqCst); () } }
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with c = Counter(atomic(0)) {
        with ex = Pool[rx, th](slots[al]()) {
            ex.spawn(|| -> Unit { c.tick() });
            ex.spawn(|| -> Unit { c.tick() });
            ()
        }
    };
    0
}
