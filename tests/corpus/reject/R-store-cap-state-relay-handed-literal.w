// corpus.md §5.K R-store-cap-state-relay-handed-literal ❌ W-ClosureBorrow: A relay W[d] installed inside a handed-on literal over the literal's own capability parameter; the literal stores its argument via put[w].
// A design-review repro of kernel T′ (round r15433, spikes/r15433-reviews/DesignReview/p/i03_relay_handed_literal.w), accepted at 9510db296; closed by holder positions (R-Store clauses 14, 15).
//~ ERROR W-ClosureBorrow @12
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
handler W[e: E] for E { tail get() { e.get() } tail rd() { e.rd() } }
fn put[e: E](p: &Int) -> Unit { let q = e.get(); *q = p; () }
fn app[e: E](f: fn[d: E](&Int) -> Unit) -> Int { { let x = 5; f[e](&x); 0 }; let y = 9; e.rd() }
fn main[al: Alloc, fr: Free]() -> Int { let z = 1; let r = &z; with h = H[fr](new[al] (&mut r)) { app[h](fn[d: E] |p: &Int| -> Unit { with w = W[d] { put[w](p) } }) } }
