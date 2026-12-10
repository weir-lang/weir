// corpus.md §5.R.2 A-par-self-field-borrow-atomic ✅ R-par-self-field-borrow-body-write with `n` an `Atomic[Int]`: the body's `atomic_store` beside the branch's `atomic_load` through `*self.r` is synchronised, no plain write (decision 553)
// Default path: value 5.
//~ OUTCOME value 5
effect E { once op wait() -> Unit; }
handler H[th: Threads](s: Slots[Unit, once], r: &Atomic[Int]) for E shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else { () }
            } else { let x = atomic_load(self.r, Acquire); () }
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let n = atomic<Int>(0);
    with e = H[th](slots[al](), &n) {
        e.wait();
        atomic_store(&n, 5, Release)
    };
    atomic_load(&n, SeqCst)
}
