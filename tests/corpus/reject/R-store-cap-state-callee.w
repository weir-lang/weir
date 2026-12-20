// corpus.md §5.K R-store-cap-state-callee ❌ R-Escape: as R-store-cap-state-op-result, but `put` stores the borrow it is handed, which `g`'s outer set admits; the caller handing `put` the capability and `&x` of a block local lands `&x` where `h`'s `get` lends, `r`
// A call supplied a capability whose op lends an `&mut` may store what it hands there, as through an `&mut` argument (R-Store clauses 4, 15; decision 15320; hole 14965). Borrow-liveness monitor.
//~ ERROR R-Escape @15
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
fn put[e: E](p: &Int) -> Unit { let q = e.get(); *q = p; () }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) {
        {
            let x = 5; put[h](&x)
        };
        let y = 9;
        h.rd()
    }
}
