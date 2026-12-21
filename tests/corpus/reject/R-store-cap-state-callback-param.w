// corpus.md §5.K R-store-cap-state-callback-param ❌ W-ClosureBorrow: a callback literal with a capability parameter `d: E` stores its argument where `d`'s op lends (`*d.get() = p`); `run` calls it with `h` and a borrow of a block local, then `h.rd()` reads it after the block
// A literal's own capability parameter's holder positions are storage outside it, as a captured capability's state is, so code handed on stores nothing there (W-ClosureBorrow clause 5; R-Store clauses 8, 15; decision 15324's route 2). Borrow-liveness monitor.
//~ ERROR W-ClosureBorrow @15
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
fn run[al: Alloc, fr: Free](f: fn[e: E](&Int) -> Unit) -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { { let x = 5; f[h](&x); 0 }; let y = 9; h.rd() }
}
fn main[al: Alloc, fr: Free]() -> Int {
    run[al, fr](fn[e: E] |p: &Int| -> Unit { let q = e.get(); *q = p; () })
}
