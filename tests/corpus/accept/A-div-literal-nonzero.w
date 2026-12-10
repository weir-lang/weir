// corpus.md §5.K.27 A-div-literal-nonzero ✅ R-OverflowFact
// A literal divisor `2u32` is nonzero, so `div_proved` accepts it with no fact in scope: the `≠ 0` query on a constant holds in the `Zero` term branch of `entails_ne`.
//~ OUTCOME value 5
fn d(a: u32) -> u32 {
    div_proved(a, 2u32)
}
fn main() -> u32 {
    d(10u32)
}
