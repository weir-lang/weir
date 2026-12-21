// corpus.md §5.K R-store-cap-state-callback-param-received ❌ W-ClosureBorrow: `app`, handed a capability `e` and a callback with a capability parameter, calls it with `e` and a borrow of its own block local; the literal stores its argument where its parameter's op lends, and `e.rd()` reads it after the block
// The literal's own capability parameter's holder positions are outside it whatever capability its caller supplies, here one it received (W-ClosureBorrow clause 5; R-Store clause 15). Borrow-liveness monitor.
//~ ERROR W-ClosureBorrow @14
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }

fn app[e: E](f: fn[d: E](&Int) -> Unit) -> Int { { let x = 5; f[e](&x); 0 }; let y = 9; e.rd() }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { app[h](fn[d: E] |p: &Int| -> Unit { let q = d.get(); *q = p; () }) }
}
