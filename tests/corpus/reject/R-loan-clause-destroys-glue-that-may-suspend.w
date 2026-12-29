// corpus.md §5.K.207 R-loan-clause-destroys-glue-that-may-suspend ❌ R-Loan, R-Conform: a `tail` clause of an exclusive handler destroys a value whose glue performs a `once` op
// The destroying code reads it off the glue's summary (R-Call clause 2).
//~ ERROR R-Conform @9
//~ ERROR R-Loan @9
//~ UNCHECKED outcome
effect E { once op o() -> Unit; }
struct S: destruct { n: Int } drop[d: E] { shield { d.o() } }
effect F { tail op q(s: S) -> Unit; }
handler H[b: E](mut n: Int) for F { tail q(s: S) { self.n = 1; destroy s } }
fn main() -> Int { 0 }
