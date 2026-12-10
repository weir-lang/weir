// corpus.md §5.W.1 R-fact-operand-range-target-term ❌ R-OverflowFact: an operation operand of `usize` lies within the widest target's range, not the 32-bit floor, so a term past the floor does not bound it plus `1`
// Hole 4560: `sub_proved(a, b)` was taken to be at most `2^32 - 1` (the floor clause 14 checks against), so `+ 1` was at most `2^32 <= t`, a `usize` term, and `t` no target's value exceeds. On a 64-bit target `a - b` reaches `2^64 - 1`. Now the operand is at most `2^64 - 1` (clause 17), and `a - b + 1` is bounded only by `a - 0 + 1`, which nothing keeps in range. Unchecked, `f(2^64 - 1, 0, 2^32)` overflows: `fact`.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn f(a: usize, b: usize, t: usize) -> usize requires b <= a, 4294967296usize <= t {
    add_proved(sub_proved(a, b), 1usize)
}
fn main() -> usize { f(18446744073709551615usize, 0usize, 4294967296usize) }
