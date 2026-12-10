// corpus.md §5.W.1 R-fact-field-assigned ❌ R-OverflowFact
// Assigning a field through `&mut` replaces what is known of it: `v.len` is `u32::MAX` at the add.
//~ ERROR R-OverflowFact @7
//~ UNCHECKED violation fact
struct V: forget copy { len: u32, cap: u32 }
fn g(v: &mut V) -> u32 {
    if v.len < v.cap { v.len = 4294967295u32; add_proved(v.len, 1u32) } else { 0u32 }
}
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    g(&mut v)
}
