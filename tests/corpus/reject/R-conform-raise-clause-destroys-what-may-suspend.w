// corpus.md §5.K.207 R-conform-raise-clause-destroys-what-may-suspend ❌ R-Loan, R-Conform: a `raise` clause destroys a value whose glue performs a `once` op of an outer capability: an S edge no `raise` clause may have, which resumes no body that could take it
// The clause is judged as a `terminal` one is.
//~ ERROR R-Conform @9
//~ ERROR R-Loan @9
//~ UNCHECKED outcome
effect E { once op o() -> Unit; }
struct S: destruct { n: Int } drop[d: E] { d.o() }
effect F { raise op r(s: S) -> !; }
handler H[b: E] for F { raise r(s: S) { destroy s } }
fn main() -> Int { 0 }
