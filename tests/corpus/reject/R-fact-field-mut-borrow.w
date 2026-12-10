// corpus.md §5.W.1 R-fact-field-mut-borrow ❌ R-OverflowFact
// An `&mut` borrow of a local may write any of its fields later: no fact names `v.len` from then on.
//~ ERROR R-OverflowFact @8
//~ UNCHECKED violation fact
struct V: forget copy { len: u32, cap: u32 }
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    if v.len < 10u32 { let m = &mut v; m.len = 4294967295u32; add_proved(v.len, 1u32) } else { 0u32 }
}
