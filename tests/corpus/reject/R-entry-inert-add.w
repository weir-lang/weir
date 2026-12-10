// corpus.md §5.K.28 R-entry-inert-add ❌ R-EntryFact
// `saturating_add(n, h(&mut k))` has an argument that calls `h`, whose footprint writes through its `&mut`, so the argument list is not inert and `requires i < 10u32` cannot be checked on `i`; the call is refused.
//~ ERROR R-EntryFact @15
fn h(c: &mut u32) -> u32 {
    *c = 0u32;
    0u32
}
fn f(i: u32, n: u32) -> u32 requires i < 10u32 {
    add_proved(i, 1u32) +% n
}
fn main() -> u32 {
    let i = 3u32;
    let n = 4u32;
    let k = 1u32;
    f(i, saturating_add(n, h(&mut k)))
}
