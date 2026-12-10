// corpus.md §5.K.27 A-overflow-infeasible-sum-terms ✅ R-OverflowFact
// `x < 5u32` and `x > 10u32` cannot both hold, so the inner branch is unreachable and its facts are infeasible: `add_proved(x, y)` there is accepted although no bound of either term gives the sum a bound (R-OverflowFact clause 13 holds on a path no run reaches). The call with x = 1 returns 0.
//~ OUTCOME value 0
fn f(x: u32, y: u32) -> u32 {
    if x < 5u32 {
        if x > 10u32 { add_proved(x, y) } else { 0u32 }
    } else { 0u32 }
}
fn main() -> u32 {
    f(1u32, 2u32)
}
