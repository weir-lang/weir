// corpus.md §5.K R-store-cap-state-with-field ❌ R-Escape: a handler `V[e]`'s clause stores its field's borrow through its Δ_inst capability's `&mut` op result; `main` installs `V[h]` over `&x` of a block local, and `h`'s `rd` reads it after the block
// A `with` supplied a capability whose op lends an `&mut` may store what its fields borrow there (R-Store clause 15; decision 15320; hole 14965). Borrow-liveness monitor.
//~ ERROR R-Escape @17
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
effect F { tail op go() -> Unit; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
handler V[e: E](b: &Int) for F { tail go() { let q = e.get(); *q = self.b; () } }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) {
        {
            let x = 5;
            with v = V[h](&x) { v.go() }
        };
        let y = 9;
        h.rd()
    }
}
