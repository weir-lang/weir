// corpus.md §5.U A-exec-break-loop ✅ R-Par
//~ OUTCOME value 2
//~ EVERY value 2
//~ TRACE t, t

// A `par` branch runs its own `loop` and exits it with `break`, while `return` and `break` out of the branch itself are R-Par.
effect Ex { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler P[th: Threads](s: Slots[Unit, once]) for Ex shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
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
fn main[th: Threads, al: Alloc]() -> Int {
    let n = atomic(0);
    with ex = P[th](slots[al]()) {
        ex.spawn(|| -> Unit { let o = fetch_add(&n, 1, SeqCst); event("t") });
        ex.spawn(|| -> Unit { let o = fetch_add(&n, 1, SeqCst); event("t") });
        ()
    };
    atomic_load(&n, SeqCst)
}
