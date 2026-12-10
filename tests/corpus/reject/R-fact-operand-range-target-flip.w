// corpus.md §5.W.1 R-fact-operand-range-target-flip ❌ R-OverflowFact: a literal minus an operation operand of `usize` is not at least the literal minus the 32-bit floor
// Hole 4560: `rem_proved(a, b)` was taken to be at most `2^32 - 1`, so `(2^32 - 1) - rem` was at least `0`. On a 64-bit target the remainder by `b = 2^40` reaches `2^40 - 1`. Now the operand is at most `2^64 - 1` (clause 17) and below `b`, which nothing bounds by `2^32`. Unchecked, `f(2^40 - 1, 2^40)` underflows: `fact`.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn f(a: usize, b: usize) -> usize requires 0usize < b {
    sub_proved(4294967295usize, rem_proved(a, b))
}
fn main() -> usize { f(1099511627775usize, 1099511627776usize) }
