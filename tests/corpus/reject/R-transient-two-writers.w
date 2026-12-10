// corpus.md §5.K.28 R-transient-two-writers ❌ R-OverflowFact
// Two `&mut` arguments make `g` a call that may change `x` behind the path, so `x` stays unsettled after the call and `add_proved(x, 1u32)` is refused even after `x = 3u32`.
//~ ERROR R-OverflowFact @14
fn g(a: &mut u32, b: &mut u32) -> u32 {
    *a = 1u32;
    *b = 2u32;
    0u32
}
fn main() -> u32 {
    let x = 3u32;
    let y = 4u32;
    let k = g(&mut x, &mut y);
    x = 3u32;
    add_proved(x, 1u32) +% k
}
