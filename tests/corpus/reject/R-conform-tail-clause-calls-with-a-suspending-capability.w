// corpus.md §5.K.207 R-conform-tail-clause-calls-with-a-suspending-capability ❌ R-Conform, R-Loan: `f` performs the `once` op of `c`, so a call of it takes that S edge (R-Call), and a `tail` clause lets none out
// The twin A-pause-excl-clause-calls-what-reads performs only the `tail` op.
//~ ERROR R-Conform @9
//~ ERROR R-Loan @9
//~ UNCHECKED outcome
effect Go { tail op go() -> Unit; }
effect E { once op wait() -> Unit; tail op tell(n: Int) -> Unit; }
fn f[c: E]() -> Unit { c.tell(1); c.wait() }
handler H[c: E] for Go { tail go() { f[c]() } }
fn main() -> Int { 0 }
