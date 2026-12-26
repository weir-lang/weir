// corpus.md §5.S.2 R-loan-op-clause-puts-its-fields ❌ R-Loan: what a clause may put through an `&mut` its op is handed is what its handler's fields borrow, whether or not it does
//~ ERROR R-Loan @8
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect E { tail op put(p: &mut &Int) -> Unit; }
handler H(r: &Int) for E { tail put(p: &mut &Int) { *p = self.r } }
handler Idle(r: &Int) for E { tail put(p: &mut &Int) { () } }
fn put() -> Int { let x = 1; let y = 2; let a = &y; with h = H(&x) { h.put(&mut a) }; x = 5; *a }
fn may() -> Int { let x = 1; let y = 2; let a = &y; with h = Idle(&x) { h.put(&mut a) }; x = 5; *a }
fn main() -> Int { put() +% may() }
