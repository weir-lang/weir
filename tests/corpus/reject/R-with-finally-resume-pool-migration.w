// corpus.md §5.K.24 R-with-finally-resume-pool-migration ❌ R-OnAbort
// `H`'s `finally` resumes the body, which suspends on `Pool` `ex`: the resume envelope's migration becomes the body's, a migration of `ex`'s instance that stops at its `with` (`Eff::resumes`), not one of every frame, so `Pool`'s resume envelope (a resumed body never migrates the task) holds at `with ex`. The R-OnAbort at the `resume` is `H`'s cleanup crossing (`ex.readable` is `once`). (kills `src/check/eff.rs:786:5: replace resume_moves -> bool with false`)
//~ ERROR R-OnAbort @46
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
effect E { once op e() -> Unit; }
handler H(mut q: Queue[Unit, once]) for E {
    once e() cont k { push(self.q, k) }
    finally { let k = pop(self.q); resume k(()) on_abort { drop_empty(self.q) }; drop_empty(self.q) }
}
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {

    with ex = Pool[rx, th](slots[al]()) {
        with h = H(queue()) { h.e(); ex.readable(0) }
    };
    0
}
