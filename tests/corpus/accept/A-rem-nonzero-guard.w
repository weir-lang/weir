// corpus.md §5.W.1 A-rem-nonzero-guard ✅ R-OverflowFact
// `0u32 < b` pins the remainder's divisor nonzero, so `rem_proved(a, b)` is accepted; 10 % 3 is 1.
//~ OUTCOME value 1
fn r(a: u32, b: u32) -> u32 {
    if 0u32 < b { rem_proved(a, b) } else { 0u32 }
}
fn main() -> u32 {
    r(10u32, 3u32)
}
