// corpus.md §5.K.28 R-unstable-local-fact ❌ R-OverflowFact
// `x` is borrowed mutably and stays unsettled, so `x < 5u32` pins no fact and `add_proved(x, 1u32)` is refused.
//~ ERROR R-OverflowFact @8
fn main() -> u32 {
    let x = 3u32;
    let r = &mut x;
    *r = 4u32;
    if x < 5u32 { add_proved(x, 1u32) } else { 0u32 }
}
