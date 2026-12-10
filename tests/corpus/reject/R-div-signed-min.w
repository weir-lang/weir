// corpus.md §5.W.1 R-div-signed-min ❌ R-OverflowFact
// `b != 0` excludes a zero divisor but not `MIN / -1`, so `div_proved(a, b)` is rejected; unchecked with `a = i32::MIN` and `b = -1` the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn q(a: i32, b: i32) -> i32 {
    if b == 0i32 { 0i32 } else { div_proved(a, b) }
}
fn main() -> i32 {
    let m = 0i32 -% 2147483647i32 -% 1i32;
    q(m, 0i32 -% 1i32)
}
