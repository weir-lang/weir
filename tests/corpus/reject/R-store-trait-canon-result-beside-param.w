// corpus.md §5.K R-store-trait-canon-result-beside-param ❌ R-Store: R-store-trait-canon-row-lends with the trait op's receiver an `&mut &Int` local of `g`, which the result may also borrow; the local and the stored borrow's referent end together
// An op's result may point into the capability's state directly beside a borrow-carrying `&mut` parameter's place, which the same perform may have made reach that state: the store's frontier keeps the state (R-Store clauses 9, 15; decision 15493). Borrow-liveness monitor.
//~ ERROR R-Store @12
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
effect Tr<Self_> { tail op slot(s: &mut Self_) -> &mut &Int row {E}; }
handler SlC[c: E] for Tr<&Int> { tail slot(s: &mut &Int) { c.get() } }
canon Tr<&Int> = SlC;
fn g[t: Tr<&Int>]() -> Int { { let y = 5; let w = 1; let s0 = &w; let q = t.slot(&mut s0); *q = &y; () }; 0 }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) {
        with t = canon Tr<&Int>[h] { g[t]() };
        let w2 = 9;
        h.rd()
    }
}
