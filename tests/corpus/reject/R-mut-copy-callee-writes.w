// corpus.md §5.S.7 R-mut-copy-callee-writes ❌ R-HandOut, R-Loan: the parameter is handed to a callee `set(r)` that writes through it while `p` lives (hunt h14) (decision 7940)
// A call operand's copy is reserved while the later operands run and activated at the call as `&mut *r` written there (clause 16): it ends the instance's loan.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn set(x: &mut Int) -> Unit { *x = 5 }
fn g(r: &mut Int) -> Int { with a = HS(r) { let p = a.peek(); set(r); *p } }
fn main() -> Int { let n = 1; g(&mut n) }
