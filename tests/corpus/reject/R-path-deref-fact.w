// corpus.md §5.K.28 R-path-deref-fact ❌ R-OverflowFact
// `*r` is not an operand of the fact fragment, so `add_proved(*r, 1u32)` is refused even though `*r < 5u32` holds.
//~ ERROR R-OverflowFact @5
fn f(r: &u32) -> u32 {
    if *r < 5u32 { add_proved(*r, 1u32) } else { 0u32 }
}
fn main() -> u32 {
    let x = 3u32;
    f(&x)
}
