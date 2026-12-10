// corpus.md §5.W.1 R-fact-field-kept-mut ❌ R-OverflowFact
// A call whose result may hold the `&mut` keeps it: the place may change behind the path from then on.
//~ ERROR R-OverflowFact @10
//~ UNCHECKED violation fact
struct V: forget copy { len: u32, cap: u32 }
fn keep(v: &mut V) -> &mut V { v }
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    let m = keep(&mut v);
    if v.len < 10u32 { m.len = 4294967295u32; add_proved(v.len, 1u32) } else { 0u32 }
}
