// corpus.md §5.S R-loan-with-field-holds-op-result-kernel ❌ R-Bound: `g`'s op result borrows `c`'s state and is handed to `Keep`'s field, so the `with` holds it while its body performs on `c`, which needs `c: shared`
// A `with` instance holds what its fields borrow until the `with` ends, whatever its clauses read later (R-Loan clause 16): `r = c.get(&x)` may borrow `c`'s state (its declared result), and `Keep(r)` stores it in `k`'s state, so `c.get(&x)` in the body enters `c` while the borrow is held. `c` is a capability parameter, so the loan is a bound component (`c: shared`), and `Own`'s exclusive receiver fails it at the call (R-Bound, blamed on R-Loan). Inside Kernel W: `KW.check`'s `entryLoans` counts a `with`'s own instance among the borrowers (`CapInfo.withHeld`; found by the fragment generator, seed 43801). Static only: `Own`'s clause writes nothing.
//~ ERROR R-Bound @13
effect Get { tail op get(p: &Int) -> &Int; }
handler Keep(f: &Int) for Get {
    tail get(p: &Int) { p }
}
handler Own(n: Int) for Get {
    tail get(p: &Int) { &self.n }
}
fn g[c: Get]() -> Int { let x = 9; let r = c.get(&x); let z = with k = Keep(r) { let q = c.get(&x); 1 }; x }
fn main() -> Int {
    with w = Own(0) { g[w]() }
}
