// corpus.md §5.K.196 R-mut-gate-fact-sub-upper-pair ❌ R-OverflowFact: `x - rem_proved(a, 10i8)` under `x >= -119`: the remainder's upper bound `9` bounds the difference from below only; from above it takes the remainder's lower bound, here its type's `-128`, so `x - r <= x + 128` is not within `i8` (clause 17)
// (kills `src/check/facts.rs:1546:53: replace match guard !sub with true in Checker<'p>::sum_bounds`, as of b3dd1345, under which an upper bound of each operand gave the difference the upper bound `x - 9` and it was accepted) `f(127, -9)` computes `127 + 9`.
//~ ERROR R-OverflowFact @5
//~ UNCHECKED violation fact
fn f(x: i8, a: i8) -> i8 requires 0i8 <= x + 119i8 { sub_proved(x, rem_proved(a, 10i8)) }
fn main() -> Int { wrap<i8, Int>(f(127i8, 0i8 -% 9i8)) }
