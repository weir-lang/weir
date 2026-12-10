// corpus.md §5.R.3 R-held-move-not-portable ❌ R-Spawn

// A task moves a non-portable `Rc` into a task of a `cross` executor whose `finally` runs tasks on two threads (migration monitor).
//~ ERROR R-Spawn @28
//~ UNCHECKED violation migration
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Drain[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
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
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    with ex = Drain[th](slots[al]()) {
        ex.spawn(|| -> Unit {
            let d = rc[al](1);
            ex.spawn(move(d on_abort { destroy d }) || -> Unit { let v = *d; destroy d })
        })
    };
    0
}
