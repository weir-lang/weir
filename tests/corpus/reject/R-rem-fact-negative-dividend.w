// corpus.md §5.W.1 R-rem-fact-negative-dividend ❌ R-OverflowFact
// A-rem-fact-signed-sign without `0 <= x`: a signed remainder takes the dividend's sign, so `r = rem_proved(x, n)` gives `r < n` but not `0 <= r`, and `(n - 1) - r` may pass `i32::MAX`. Unchecked with `n = 2^30 + 1` and `x = -2^30`, `r = -2^30` and the subtraction is `2^31`: the `fact` monitor fires.
//~ ERROR R-OverflowFact @8
//~ UNCHECKED violation fact
fn f(x: i32, n: i32) -> i32 {
    if 0i32 < n {
        let r = rem_proved(x, n);
        sub_proved(sub_proved(n, 1i32), r)
    } else { 0i32 }
}
fn main() -> i32 { f(0i32 -% 1073741824i32, 1073741825i32) }
