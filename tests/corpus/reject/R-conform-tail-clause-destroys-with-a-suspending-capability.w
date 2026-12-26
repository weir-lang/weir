// corpus.md §5.K.207 R-conform-tail-clause-destroys-with-a-suspending-capability ❌ R-Conform, R-Loan: the glue of `S` performs only the `tail` op of `c`, but ending a value takes the S edges of what its glue is given, as a call does
// Found among generated programs, beside the self-hosted check, which accepted it.
//~ ERROR R-Conform @9
//~ ERROR R-Loan @9
//~ UNCHECKED outcome
effect Go { tail op go() -> Unit; }
effect E { once op wait() -> Unit; tail op tell(n: Int) -> Unit; }
struct S: destruct {} drop[c: E] { c.tell(1) }
handler H[c: E] for Go { tail go() { let s = S {}; destroy[c] s } }
fn main() -> Int { 0 }
