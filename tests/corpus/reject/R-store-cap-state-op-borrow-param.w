// corpus.md §5.K R-store-cap-state-op-borrow-param ❌ R-Store: R-store-cap-state-op-result with `get` taking a borrow parameter: `g` stores a borrow of its block local through `e.get(&w)`'s result, which reborrows the `&mut` a `Box` field holds
// Only a trait method whose handler this code does not know lends no capability state for taking a borrow (decision 15323): `E` is no trait, so its state stands for what `get` lends, outer storage (R-Store clauses 6, 15; decision 15320). Borrow-liveness monitor.
//~ ERROR R-Store @10
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get(d: &Int) -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get(d: &Int) { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
fn g[e: E]() -> Int {
    { let x = 5; let w = 0; let q = e.get(&w); *q = &x; 0 };
    let y = 9;
    e.rd()
}
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { g[h]() }
}
