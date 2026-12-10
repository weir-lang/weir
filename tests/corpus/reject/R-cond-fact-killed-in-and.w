// corpus.md §5.K.63 R-cond-fact-killed-in-and ❌ R-OverflowFact
// A-cond-fact-past-other-write with `d` writing `lo` itself: the true path's `lo < hi` dies at `lo = 9u32`, where it ran (decision 730), and `sub_proved(hi, lo)` with `lo = 9`, `hi = 5` overflows (fact monitor).
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn g(lo: u32, hi: u32) -> u32 {
    if if lo < hi { lo = 9u32; true } else { false } { sub_proved(hi, lo) } else { 0u32 }
}
fn main() -> u32 { g(1u32, 5u32) }
