// corpus.md §5.W.1 A-div-signed-positive ✅ R-OverflowFact
// `b > 0i32` proves a nonzero divisor that is not `-1`, so `div_proved` on a negative dividend is accepted; -7 / 2 truncates to -3.
//~ OUTCOME value -3
fn q(a: i32, b: i32) -> i32 {
    if b > 0i32 { div_proved(a, b) } else { 0i32 }
}
fn main() -> i32 {
    q(0i32 -% 7i32, 2i32)
}
