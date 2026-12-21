// corpus.md §5.K R-store-cap-state-kept-loan-entered ❌ R-Bound, R-Escape, R-Loan: `f` stores a borrow of capability parameter `rd`'s state where `e` lends, then enters `rd.bump()`; `main` reads the lent storage after
// The state `e` stands for is a holder position of `f`'s seam, keeping the loan of `rd`'s state stored there to every exit, so `rd.bump()` enters `rd` while it is borrowed (R-Store clause 6, R-Loan) and `f` needs `rd: shared`; the call also lands `s`'s state in `h`'s lent storage (decision 15457). Receiver-loan monitor (decision 15325's N4).
//~ ERROR R-Bound @24
//~ ERROR R-Escape @24
//~ ERROR R-Loan @24
//~ UNCHECKED violation receiver-loan
// --- shared setup ---
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(k: Int, mut n: Int) for Rd { tail peek() { &self.k } tail bump() { self.n = self.n +% 1 } }
effect E { tail op get() -> &mut &Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } finally { let b = self.k; destroy b } }
fn put[e: E](p: &Int) -> Unit { let q = e.get(); *q = p; () }
fn f[rd: Rd, e: E]() -> Int {
    let p = rd.peek();
    put[e](p);
    rd.bump();
    0
}
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with s = S(2, 1) {
        with h = H[fr](new[al] (&mut r)) { f[s, h]() };
        *r
    }
}
