// corpus.md §5.R.2 A-par-self-field-borrow-body-reads ✅ R-par-self-field-borrow-body-write with a body that only reads `n` beside the branch reading `*self.r`, and writes it once the `with` has ended (decision 553)
// Default path: value 6.
//~ OUTCOME value 6
effect E { once op wait() -> Unit; }
handler H[th: Threads](s: Slots[Unit, once], r: &Int) for E shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else { () }
            } else { let x = *self.r; () }
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let n = 1;
    let m = 0;
    with e = H[th](slots[al](), &n) {
        e.wait();
        m = n
    };
    n = 5;
    n +% m
}
