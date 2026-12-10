// corpus.md §5.K.40 R-par-self-field-borrow-shared-local ❌ R-Loan: R-par-self-field-borrow-body-write with the branches also sharing a local `c` that borrows nothing
// A shared local that does not reach `*self` adds no read of the fields' referents, and takes none away: `*self.r` is still read beside the resumed body, which writes `n` (decision 553). Data-race monitor. The instance holds the loan `&n` until the `with` ends, so the write is R-Loan (decision 644); since decision 2980 that loan is the whole check, and the `par` marks nothing beside the body.
//~ ERROR R-Loan @24
//~ UNCHECKED violation data-race
effect E { once op wait() -> Unit; }
handler H[th: Threads](s: Slots[Unit, once], r: &Int) for E shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    finally {
        let c = 1;
        par[th] i in 0..2 {
            if i == 0 {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else { () }
            } else { let x = *self.r; let y = c; () }
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let n = 0;
    with e = H[th](slots[al](), &n) {
        e.wait();
        n = 5
    };
    n
}
