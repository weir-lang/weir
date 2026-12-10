// corpus.md §5.R.2 R-par-self-field-borrow-body-write ❌ R-Loan
// `H`'s `finally` resumes the body in one `par` branch while another reads `*self.r`, which borrows `n`; the resumed body then writes `n` on its own thread. The `with` only checked that `n` is portable (`self_held`, decision 344): no rule treated the body as a parent writing what a cross-thread child reads, as R-Spawn clause 14 does for a spawned child. `WithFacts::beside` made the body's write R-Spawn (decision 553); since decision 644 the instance holds the loan `&n` until the `with` ends, so the write is R-Loan, and since decision 2980 a `par` marks nothing beside the body: a handler that runs one holds no handle in its state, so all its branches read is what that loan holds. Data-race monitor.
//~ ERROR R-Loan @23
//~ UNCHECKED violation data-race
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
    let n = 0;
    with e = H[th](slots[al](), &n) {
        e.wait();
        n = 5
    };
    n
}
//| handler H(s: Slots<Unit, once>, r: &Int): shared strict cross for E with th: Threads {
//|     finally { par[th] i in 0..2 { if i == 0 { … resume k(()); … } else { let x = *self.r; } } … }
//| }
//| with H(slots(), &n) { wait(); n = 5; }   // R-Loan: the instance holds `&n`, which `finally`'s `par` reads beside the body
