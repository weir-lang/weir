// corpus.md §5.K.207 R-conform-tail-clause-calls-with-a-suspending-capability ❌ R-Conform, R-Loan: `f` performs only the `tail` op of `c`, but a call takes the S edges of all it is given (R-Call), and a `tail` clause lets none out
// Found among generated programs, beside the self-hosted check, which accepted it.
//~ ERROR R-Conform @9
//~ ERROR R-Loan @9
//~ UNCHECKED outcome
effect Go { tail op go() -> Unit; }
effect E { once op wait() -> Unit; tail op tell(n: Int) -> Unit; }
fn f[c: E]() -> Unit { c.tell(1) }
handler H[c: E] for Go { tail go() { f[c]() } }
fn main() -> Int { 0 }
