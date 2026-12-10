// corpus.md §5.W.1 R-fact-pair-bounds-short ❌ R-OverflowFact: the bounds a difference of two variables keeps do not stretch past what its operands' bounds give
// `n - w` is at most `n` (`w >= 0`) but nothing keeps `w >= 1`, so `n - w + 1` may be `256` (line 8). `(n - w) + k` adds a third variable, which no bound reaches (line 11). `10u8 - (n - w)` is below `0` once `n - w > 10`, which nothing rules out (line 14). Unchecked, `f(255, 0)` overflows: `fact`.
//~ ERROR R-OverflowFact @8
//~ ERROR R-OverflowFact @11
//~ ERROR R-OverflowFact @14
//~ UNCHECKED violation fact
fn f(n: u8, w: u8) -> u8 requires w <= n {
    add_proved(sub_proved(n, w), 1u8)
}
fn g(n: u8, w: u8, k: u8) -> u8 requires w <= n, w > 0 {
    add_proved(sub_proved(n, w), k)
}
fn h(n: u8, w: u8) -> u8 requires w <= n {
    sub_proved(10u8, sub_proved(n, w))
}
fn main() -> u8 {
    f(255u8, 0u8)
}
