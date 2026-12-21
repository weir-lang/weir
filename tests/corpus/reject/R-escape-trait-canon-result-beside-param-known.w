// corpus.md §5.K R-escape-trait-canon-result-beside-param-known ❌ R-Escape: R-store-trait-canon-result-beside-param with the canonical installation in view, the store in `main`'s block, where `h`'s lent storage gains the borrow and outlives it
// An op's result may point into the capability's state directly beside a borrow-carrying `&mut` parameter's place, which the same perform may have made reach that state: the store's frontier keeps the state (R-Store clauses 9, 15; decision 15493). Borrow-liveness monitor.
//~ ERROR R-Escape @16
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
effect Tr<Self_> { tail op slot(s: &mut Self_) -> &mut &Int row {E}; }
handler SlC[c: E] for Tr<&Int> { tail slot(s: &mut &Int) { c.get() } }
canon Tr<&Int> = SlC;
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) {
        with t = canon Tr<&Int>[h] { { let y = 5; let w = 1; let s0 = &w; let q = t.slot(&mut s0); *q = &y; () }; 0 };
        let w2 = 9;
        h.rd()
    }
}
