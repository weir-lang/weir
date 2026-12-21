// corpus.md §5.K R-store-cap-state-ended-loan ❌ R-Loan: `f` stores a shared borrow of its `&mut` parameter's referent where its capability lends, then writes through the `&mut`; `rd` reads the stored borrow after the call
// A capability parameter's state is a holder position of `f`'s seam: it keeps the loans stored there to every exit, which judges it as an `&mut` parameter's referent (R-Store clause 6, R-Loan; DesignReview's c09). Frozen-referent monitor.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
fn f[e: E](o: &mut Int) -> Unit { let q = e.get(); *q = &*o; *o = 3; () }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    let n = 0;
    with h = H[fr](new[al] (&mut r)) { f[h](&mut n); h.rd() }
}
