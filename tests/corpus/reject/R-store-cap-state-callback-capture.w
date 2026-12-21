// corpus.md §5.K R-store-cap-state-callback-capture ❌ W-ClosureBorrow: a callback literal stores a captured borrow of a block local where its own capability parameter's op lends; `app` calls it with `h`, and `h.rd()` reads it after the block
// The literal's capability parameter's holder positions are storage outside it (W-ClosureBorrow clause 5; R-Store clause 15; decision 15324's route 3). Borrow-liveness monitor.
//~ ERROR W-ClosureBorrow @13
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
fn app[e: E](f: fn[d: E]() -> Unit) -> Unit { f[e]() }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { { let x = 5; app[h](fn[d: E] || -> Unit { let q = d.get(); *q = &x; () }); 0 }; let y = 9; h.rd() }
}
