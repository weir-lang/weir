// corpus.md §5.K.207 R-conform-tail-clause-destroys-with-a-suspending-capability ❌ R-Conform, R-Loan: the glue of `S` performs the `once` op of `c`, so ending a value takes that S edge, as a call does
// The twin A-pause-tail-clause-destroys-what-reads performs only the `tail` op.
//~ ERROR R-Conform @9
//~ ERROR R-Loan @9
//~ UNCHECKED outcome
effect Go { tail op go() -> Unit; }
effect E { once op wait() -> Unit; tail op tell(n: Int) -> Unit; }
struct S: destruct {} drop[c: E] { c.tell(1); shield { c.wait() } }
handler H[c: E] for Go { tail go() { let s = S {}; destroy[c] s } }
fn main() -> Int { 0 }
