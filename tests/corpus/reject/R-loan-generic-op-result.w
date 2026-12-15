// corpus.md §5.V R-loan-generic-op-result ❌ R-HandOut, R-Loan
// An abstract `T` counts as carrying a borrow (`Index::carries_borrow`), so `clause_precheck` records that `Get<T>.get() -> T` hands back a borrow of `self`'s state, and entering `h.bump()` while `p` is live is R-Loan (receiver-loan monitor).
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @14
//~ UNCHECKED violation receiver-loan
effect Get<T> { tail op get() -> T; tail op bump() -> Unit; }
handler H(mut n: Int) for Get<&Int> {
    tail get() { &self.n }
    tail bump() { self.n = self.n +% 1 }
}
fn main() -> Int {
    with h = H(1) {
        let p = h.get();
        h.bump();
        *p
    }
}
