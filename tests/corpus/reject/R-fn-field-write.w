// corpus.md §5.K.28 R-fn-field-write ❌ R-OverflowFact
// A struct holding `&mut` may write through it, so passing `w` to `keep` forgets the field facts of `v`; `add_proved(v.len, 1u32)` is refused.
//~ ERROR R-OverflowFact @10
struct V: forget copy { len: u32, cap: u32 }
struct W: forget { p: &mut u32 }
fn keep(w: W) -> u32 {
    0u32
}
fn g(v: &V, w: W) -> u32 {
    if v.len < 5u32 { keep(w) +% add_proved(v.len, 1u32) } else { 0u32 }
}
fn main() -> u32 {
    let v = V { len: 3u32, cap: 9u32 };
    let y = 1u32;
    g(&v, W { p: &mut y })
}
