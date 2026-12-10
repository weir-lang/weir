// corpus.md §5.K.196 R-mut-gate-fact-add-upper-mixed ❌ R-OverflowFact: `x + rem_proved(a, 10i8)` under `0 <= x`: a sum is bounded from above by its operands' upper bounds only, `x + 9`, which `x <= 127` does not keep within `i8`; the remainder's lower bound, its type's `-128`, bounds nothing from above (clause 17)
// (kills `src/check/facts.rs:1548:53: replace match guard sub with true in Checker<'p>::sum_bounds`, as of b3dd1345, under which `x`'s upper bound plus the remainder's lower bound gave the sum the upper bound `x - 128` and it was accepted) `f(127, 9)` computes `127 + 9`.
//~ ERROR R-OverflowFact @5
//~ UNCHECKED violation fact
fn f(x: i8, a: i8) -> i8 requires 0i8 <= x { add_proved(x, rem_proved(a, 10i8)) }
fn main() -> Int { wrap<i8, Int>(f(127i8, 9i8)) }
