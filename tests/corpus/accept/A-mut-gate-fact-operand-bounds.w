// corpus.md §5.K.196 A-mut-gate-fact-operand-bounds ✅ R-OverflowFact: a remainder in a block, `{ rem_proved(a, 10u8) }`, is bounded as the remainder is, `0..=9`, so adding `1` is proved; a signed remainder with no lower bound of its own lies within its type's range, so `rem_proved(a, 10i8) + 1` is at least `-127` (clause 17, decision 4550)
// (kills `src/check/facts.rs:1466:13: delete match arm ExprKind::Block(b) in Checker<'p>::value_bounds`, under which the block had no bounds and the first `add_proved` was R-OverflowFact, and `src/check/facts.rs:2387:16: delete ! in Checker<'p>::sum_in_range`, under which the remainder lost its type's range, so the second `add_proved` had no lower bound and was R-OverflowFact; both as of b3dd1345) 37 % 10 + 1 is 8, -37 % 10 + 1 is -6: value 2.
//~ OUTCOME value 2
fn blk(a: u8) -> u8 { add_proved({ rem_proved(a, 10u8) }, 1u8) }
fn neg(a: i8) -> i8 { add_proved(rem_proved(a, 10i8), 1i8) }
fn main() -> Int { wrap<u8, Int>(blk(37u8)) +% wrap<i8, Int>(neg(0i8 -% 37i8)) }
