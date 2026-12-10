// corpus.md §5.W.1 R-fact-field-call-writes ❌ R-OverflowFact
// A call handed the `&mut` may write any field behind it: the fact about `v.len` dies at `bump(v)`.
//~ ERROR R-OverflowFact @8
//~ UNCHECKED violation fact
struct V: forget copy { len: u32, cap: u32 }
fn bump(v: &mut V) -> Unit { v.len = 4294967295u32; }
fn k(v: &mut V) -> u32 {
    if v.len < 10u32 { bump(v); add_proved(v.len, 1u32) } else { 0u32 }
}
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    k(&mut v)
}
