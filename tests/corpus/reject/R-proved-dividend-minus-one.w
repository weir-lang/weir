// corpus.md §5.W.1 R-proved-dividend-minus-one ❌ R-OverflowFact
// A divisor of `-1` reads the dividend, which must be bounded above `i32::MIN`: a call's result is not, so `div_proved(m(), -1)` is rejected, as is `rem_proved(m(), d)` where the facts keep `d` only from `0`. Unchecked, `m()` is `i32::MIN` and the `fact` monitor fires (decision 8780).
//~ ERROR R-OverflowFact @7
//~ ERROR R-OverflowFact @10
//~ UNCHECKED violation fact
fn m() -> i32 { 0i32 -% 2147483647i32 -% 1i32 }
fn q() -> i32 { div_proved(m(), sub_proved(0i32, 1i32)) }
fn r(d: i32) -> i32 {
    if d == 0i32 { 0i32 } else {
        rem_proved(m(), d)
    }
}
fn main() -> i32 {
    q() +% r(0i32 -% 1i32)
}
