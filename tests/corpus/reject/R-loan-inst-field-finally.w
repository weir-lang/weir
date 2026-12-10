// corpus.md §5.S.2 R-loan-inst-field-finally ❌ R-Loan: a `with`'s exit, whose `finally` writes through the state's `&mut n`, ends a shared loan of `n` live past it (hole 6580)
// `w = &n` is assigned in the body after its last perform and read after the `with`: its exit runs `finally`, code of the instance that writes `n` through `self.m` (R-Spawn clause 13), so the loan ends there and `*w` is R-Loan.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { () } finally { *self.m = 9 } }
fn main() -> Int {
    let n = 0;
    let z = 0;
    let w = &z;
    with h = B(&mut n) { h.bump(); w = &n };
    *w
}
