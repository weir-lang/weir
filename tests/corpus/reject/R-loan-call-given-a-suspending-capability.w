// corpus.md §5.K.207 R-loan-call-given-a-suspending-capability ❌ R-Loan, R-Conform: a `tail` clause of an exclusive handler calls `g` with a capability that has a `once` op, which `g` only reserves: a call takes the S edges of what it is given, not of what it performs
// R-Call. The neighbour of R-loan-clause-destroys-glue-that-may-suspend, by a call. Found by BoundW.
//~ ERROR R-Conform @9
//~ ERROR R-Loan @9
//~ UNCHECKED outcome
effect E { once op o() -> Unit; }
effect F { tail op q() -> Unit; }
pub fn g[reserve d: E]() -> Unit { () }
handler H[b: E](mut n: Int) for F { tail q() { self.n = 1; g[b]() } }
fn main() -> Int { 0 }
