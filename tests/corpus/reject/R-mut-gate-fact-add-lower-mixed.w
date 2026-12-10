// corpus.md §5.K.196 R-mut-gate-fact-add-lower-mixed ❌ R-OverflowFact: `x + rem_proved(a, 10i8)` under `x <= 0`: a sum is bounded from below by its operands' lower bounds only, `x - 128`, which is not within `i8`; the remainder's upper bound `9` bounds nothing from below (clause 17)
// (kills `src/check/facts.rs:1549:53: replace match guard sub with true in Checker<'p>::sum_bounds`, as of b3dd1345, under which `x`'s lower bound plus the remainder's upper bound gave the sum the lower bound `x + 9` and it was accepted) `f(-120, -9)` computes `-120 - 9`.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn f(x: i8, a: i8) -> i8 {
    if x <= 0i8 { add_proved(x, rem_proved(a, 10i8)) } else { 0i8 }
}
fn main() -> Int { wrap<i8, Int>(f(0i8 -% 120i8, 0i8 -% 9i8)) }
