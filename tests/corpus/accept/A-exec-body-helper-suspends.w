// corpus.md §5.R.1 A-exec-body-helper-suspends ✅ `wait[ex]` suspends on the executor it is given; the body and a task call it, and `main` holds `r: Rc[Int]` across the call of `run`, which installs `Pool`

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
// `wait`'s summary does not migrate: its only migration point is an S edge on its capability parameter, which the call takes with the capability supplied (decision 138). Value 1 on every path; trace `woke, woke`. Decision 138: `wait` suspends on the executor it is given; its summary does not migrate, because its only migration is an S edge on its capability parameter, which the call takes with the capability supplied (R-Call). The body and a task call it; `run`'s caller holds `r: Rc[Int]` across the call, and the frames below `Pool`'s `with` never move.
//~ OUTCOME value 1
//~ EVERY value 1
//~ TRACE woke, woke
fn wait[ex: Exec]() -> Unit { ex.readable(1); event("woke") }
fn run[rx: Reactor, th: Threads, al: Alloc]() -> Unit {
    with ex = Pool[rx, th](slots[al]()) { ex.spawn(|| -> Unit { wait[ex]() }); wait[ex]() }
}
fn main[rx: Reactor, th: Threads, al: Alloc, fr: Free]() -> Int {
    let r = rc[al](1);
    run[rx, th, al]();
    let v = *r;
    destroy r;
    v
}
