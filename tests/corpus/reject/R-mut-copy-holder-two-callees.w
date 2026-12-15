// corpus.md §5.S.7 R-mut-copy-holder-two-callees ❌ R-HandOut, R-Loan: a `copy` holder handed to an instance and then by value to a callee writing through it while `p` lives (hunt m10) (decision 7940)
// The callee's operand is a holder copy activated at the call, which ends the instance's reborrow.
//~ ERROR R-HandOut @8
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
struct S: forget copy { m: &mut Int }
handler HSS(mut s: S) for Pk2 shared { tail peek() { &*self.s.m } }
fn w(s: S) -> Unit { *s.m = 5 }
fn g(s: S) -> Int { with a = HSS(s) { let p = a.peek(); w(s); *p } }
fn main() -> Int { let n = 1; g(S { m: &mut n }) }
