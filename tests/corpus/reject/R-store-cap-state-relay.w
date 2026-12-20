// corpus.md §5.K R-store-cap-state-relay ❌ R-Escape: R-store-cap-state-callee through a relay `W[e]` whose `get` hands out its Δ_inst capability's result; `x` outlives both `with`s but not `r`, which `main` reads after them
// A known instance's state lends what its fields borrow, so the store through the relay's result lands in `r` (R-Store clause 15; decision 15320; hole 14965). Borrow-liveness monitor.
//~ ERROR R-Escape @16
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get() -> &mut &Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } finally { let b = self.k; destroy b } }
handler W[e: E] for E { tail get() { e.get() } }
fn put[e: E](p: &Int) -> Unit { let q = e.get(); *q = p; () }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    {
        let x = 5;
        with h = H[fr](new[al] (&mut r)) { with w = W[h] { put[w](&x) } }
    };
    let y = 9;
    *r
}
