// corpus.md §5.S.2 R-loan-inst-reborrow-local-value ❌ R-Loan: a `with`'s value borrows `*q`, `q = &mut n`, and its exit's `finally` writes `*q` through the state's `&mut *q` (hole 6580)
// R-loan-inst-reborrow-result's root cause with no function result: the value `&*q` refines `q`'s loan, which the field `&mut *q` refines too, so it was kept as the receiver's at the exit; only the state's own loans count, so its loan ends there and `*w` is R-Loan. Unchecked it trips frozen-referent, in Kernel W's semantics as in the interpreter (decision 6510).
//~ ERROR R-Loan @7
//~ UNCHECKED violation frozen-referent
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { () } finally { *self.m = 9 } }
fn main() -> Int { let n = 0; let q = &mut n; let w = with h = B(&mut *q) { h.bump(); &*q }; *w }
