effect Exec {
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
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
    let a = atomic(0);
    let b = atomic(0);
    with ex = Pool[th](slots[al]()) {
        ex.spawn(|| -> Unit { let o = fetch_add(&a, 1, SeqCst); () });
        ex.spawn(|| -> Unit { let o = fetch_add(&b, 1, SeqCst); () })
    };
    atomic_load(&a, SeqCst) +% atomic_load(&b, SeqCst)
}
