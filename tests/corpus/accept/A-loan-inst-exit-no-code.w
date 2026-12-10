// corpus.md §5.S.2 A-loan-inst-exit-no-code ✅ value 0: R-loan-inst-field-finally's neighbour, a `with` whose handler has no `finally` and whose clause runs nothing after a `resume`: its exit runs no code, so a shared loan of `n` stays live across it
// `B` holds `&mut n` but no code of it runs at the exit (R-Loan clause 15 ends loans only where the instance's code runs: `finally`, a clause's code after its `resume`; a field's glue runs only in `finally`, which state needing destruction must have, W-ExplicitDrop), so `w = &n` taken in the body is read after the `with` (decision 6582).
//~ OUTCOME value 0
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { () } }
fn main() -> Int {
    let n = 0;
    let z = 0;
    let w = &z;
    with h = B(&mut n) { h.bump(); w = &n };
    *w
}
