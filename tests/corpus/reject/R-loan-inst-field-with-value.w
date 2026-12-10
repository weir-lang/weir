// corpus.md §5.S.2 R-loan-inst-field-with-value ❌ R-Loan: a `with` whose value borrows `n` ends that loan at its exit, whose `finally` writes `n` through the state's `&mut n` (hole 6580)
// The `with`'s value `&n` is held while its exit runs (R-With clause 14), and `finally` writes `n` through `self.m`: the value's loan ends there, so `*w` is R-Loan.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { () } finally { *self.m = 9 } }
fn main() -> Int {
    let n = 0;
    let w = with h = B(&mut n) { h.bump(); &n };
    *w
}
