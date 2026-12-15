// corpus.md §5.K.48 R-op-result-generic-field-lends-state ❌ R-HandOut, R-Loan: an op of a generic handler returning `&Int` may lend its state when a field's type is the type parameter, so a perform that writes the state while the result is held is R-Loan
// (kills `src/check/handlers.rs:2276:24: delete ! in Checker<'p>::state_lends`) a field of the type parameter may be of any type, so a result holding a borrow may lend the state (`state_lends`); the clause does.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation receiver-loan
effect E { tail op get() -> &Int; tail op bump() -> Unit; }
handler H<T: copy>(t: T, mut n: Int) for E { tail get() { &self.n } tail bump() { self.n = self.n +% 1; } }
fn main() -> Int { with h = H<Int>(0, 3) { let p = h.get(); h.bump(); *p } }
