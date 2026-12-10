// corpus.md §5.W.1 R-fact-mask-negative ❌ R-EntryFact: a signed `x & m` with neither operand known to be at least `0` has no bound, so it proves neither `0 <= i` nor `i < 32`
// Clause 18 bounds `x & m` only by an operand at least `0` (decision 9590): two negative operands give a negative result. Unchecked, `-5 & -1` is `-5` and `need`'s entry fact fires `fact`.
//~ ERROR R-EntryFact @6
//~ UNCHECKED violation fact
fn need(i: i64) -> i64 requires 0 <= i, i < 32 { i }
fn signed(x: i64, m: i64) -> i64 requires m < 32 { need(bit_and(x, m)) }
fn main() -> i64 { signed(sub_proved(0i64, 5i64), sub_proved(0i64, 1i64)) }
