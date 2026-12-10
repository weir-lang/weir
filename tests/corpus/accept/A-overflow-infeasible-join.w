// corpus.md §5.K.27 A-overflow-infeasible-join ✅ R-OverflowFact
// `a < b` and `b < a` cannot both hold, so the inner branch is unreachable and its facts are infeasible; `add_proved(a, 1u32)` there is accepted, and the call with a = 3, b = 5 returns 0.
//~ OUTCOME value 0
fn f(a: u32, b: u32) -> u32 {
    if a < b { if b < a { add_proved(a, 1u32) } else { 0u32 } } else { 0u32 }
}
fn main() -> u32 {
    f(3u32, 5u32)
}
