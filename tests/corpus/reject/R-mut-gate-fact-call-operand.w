// corpus.md §5.K.196 R-mut-gate-fact-call-operand ❌ R-OverflowFact: `add_proved(f(), 0i8)`: an operand with no bounds, the result of a `pub` callee declaring no `ensures`, makes the sum unproved, even by `0` (clause 13); only an operand that is an operation the fragment bounds also lies within its type's range (clause 17)
// (kills `src/check/facts.rs:2387:16: delete ! in Checker<'p>::sum_in_range` and `src/check/facts.rs:2387:31: replace && with || in Checker<'p>::sum_in_range`, as of b3dd1345, under which the call's result was given its type's range as bounds and the sum by `0` was accepted) The sum by `0` cannot overflow: the case pins the rule's text, not a dynamic property.
//~ ERROR R-OverflowFact @5
pub fn f() -> i8 { 5i8 }
fn g() -> i8 { add_proved(f(), 0i8) }
fn main() -> Int { wrap<i8, Int>(g()) }
