// corpus.md §5.K R-store-cap-state-op-result ❌ R-Store: `get` reborrows the `&mut` a `Box` field holds (`reb(*self.k)`), and `g`, handed only the capability, stores a borrow of its own block local through the op result; `rd` reads it after the block
// A capability parameter's state stands for what its ops' `&mut` results lend, storage that outlives `g` (R-Store clauses 6, 15; decision 15320; hole 14965). Borrow-liveness monitor.
//~ ERROR R-Store @10
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
fn g[e: E]() -> Int {
    { let x = 5; let q = e.get(); *q = &x; 0 };
    let y = 9;
    e.rd()
}
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { g[h]() }
}
