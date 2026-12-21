// corpus.md §5.K R-store-cap-state-dyn-param ❌ R-Dyn: a `dyn` box whose closure takes a capability parameter `d: E` stores its argument where `d`'s op lends; called with `h` and a borrow of a block local, `h.rd()` reads it after the block
// A boxed closure's own capability parameters' holder positions are outside it (R-Dyn clause 4, W-ClosureBorrow clause 5; R-Store clause 15). Borrow-liveness monitor.
//~ ERROR R-Dyn @13
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) {
        let f: Box[_] dyn fn[d: E](&Int) -> Unit = dyn[al] fn[d: E] |v: &Int| -> Unit { let q = d.get(); *q = v; () };
        { let x = 5; f[h](&x); 0 };
        let y = 9;
        let n = h.rd();
        destroy[fr] f;
        n
    }
}
