// corpus.md §5.W.1 A-fact-pair-bounds-literal ✅ R-OverflowFact: a literal plus or minus a difference of two variables, inside its bounds
// Under `w >= 1` and `w <= n`, `n - w` lies in `0..=n - 1`, so `+ 1u8` stays at most `n` (line 5); under `n <= 10` it is at most `10`, so `10u8 - (n - w)` stays at least `0` (line 8). Decision 4431. `f(200, 5)` is 196 and `h(7, 3)` is 6: 202.
//~ OUTCOME value 202
fn f(n: u8, w: u8) -> u8 requires w <= n, w > 0 {
    add_proved(sub_proved(n, w), 1u8)
}
fn h(n: u8, w: u8) -> u8 requires w <= n, n <= 10 {
    sub_proved(10u8, sub_proved(n, w))
}
fn main() -> Int {
    wrap<u8, Int>(f(200u8, 5u8)) +% wrap<u8, Int>(h(7u8, 3u8))
}
