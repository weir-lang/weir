// corpus.md §5.K.145 A-slot-done-other-thread ✅ R-Par: `slot_done` on a thread that took nothing marks done a continuation another thread took
// `finally` takes the one ready task on thread 0, then branch 1 of a `par` calls `slot_done`: its own running count is 0, so the table's count is thread 0's, which it decrements (decision 890: the running count is per thread, the table's their sum). Resuming the task then runs it. Value 1, trace `a`. (kills `src/interp/slots.rs:237:67: replace > with < in M::slot_op`, which never finds the other thread's count and halts `slot_done` with nothing running, and `replace > with ==`, which decrements branch 1's empty count)
//~ OUTCOME value 1
//~ TRACE a
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        if slot_next(self.s) {
            let k = slot_take(self.s);
            par[th] i in 0..2 {
                if i == 1 { slot_done(self.s) } else { () }
            };
            resume k(())
        } else {
            ()
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with ex = Pool[th](slots[al]()) {
        ex.spawn(|| -> Unit { event("a") });
        ()
    };
    1
}
