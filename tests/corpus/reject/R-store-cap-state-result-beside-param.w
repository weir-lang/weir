// corpus.md §5.K R-store-cap-state-result-beside-param ❌ R-Store: an op takes an `&mut &Int` parameter and hands out the `&mut` its handler's `Box` field holds; `g`, handed the capability, stores a borrow of its own block local through the result, which also borrows `s0`; `main` reads after
// An op's result may point into the capability's state directly beside a borrow-carrying `&mut` parameter's place, which the same perform may have made reach that state: the store's frontier keeps the state (R-Store clauses 9, 15; decision 15493). Borrow-liveness monitor.
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
fn reb(p: &mut &Int) -> &mut &Int { p }
effect F { tail op slot(s: &mut &Int) -> &mut &Int; }
handler FH[fr: Free](k: Box[_] &mut &Int) for F { tail slot(s: &mut &Int) { reb(*self.k) } finally { let b = self.k; destroy b } }
fn g[t: F]() -> Int { { let y = 5; let w = 1; let s0 = &w; let q = t.slot(&mut s0); *q = &y; () }; 0 }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    { with t = FH[fr](new[al] (&mut r)) { g[t]() }; let w2 = 9; *r }
}
