// corpus.md §5.W.17 R-canon-bound-suspend ❌ R-Canon, R-Conform, R-Loan

// `Step`'s row names `Yield`, whose op is `linear`: the clause of `StepInt` may suspend the installation's body, which the trait bound excludes (R-Canon clause 3); R-Conform already forbids the S edge out of a `tail` clause, and the perform takes it under the clause's own exclusive loan (R-Loan). Static only.
// --- shared setup ---
effect Yield { linear op yield(v: Int) -> Unit; }
effect Step<Self_> { tail op step(x: &Self_) -> Unit row { Yield }; }
handler StepInt[y: Yield] for Step<Int> { tail step(x: &Int) { y.yield(*x) } }
// --- case ---
//~ ERROR R-Conform @7
//~ ERROR R-Loan @7
//~ ERROR R-Canon @12
canon Step<Int> = StepInt;
fn main() -> Int { 0 }
