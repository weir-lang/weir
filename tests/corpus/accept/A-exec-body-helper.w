// corpus.md §5.R.1 A-exec-body-helper ✅ The body calls `go[ex]()`, which spawns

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
// Was R-exec-body-helper (R-Bound, decision 135): the call takes `ex`'s S edges, whose migration now stops at the `with` (decision 138). Value 0 on every path. Decision 138 (was R-exec-body-helper): the `with` body passes `ex` to a helper. The call takes `ex`'s S edges, and their migration is per capability (`Eff::resumes`): it stops at `Pool`'s `with`, whose clauses never `migrate()`, so the resume envelope holds.
//~ OUTCOME value 0
//~ EVERY value 0
fn go[ex: Exec]() -> Unit { ex.spawn(|| -> Unit { () }) }
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with ex = Pool[rx, th](slots[al]()) { go[ex]() };
    0
}
