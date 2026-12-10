// corpus.md §5.W.1 R-fact-field-alias-write ❌ R-Loan, R-OverflowFact
// A write to a local's field forgets every field read through a borrow, which may point at it: `r.len` after `v.len = MAX`.
//~ ERROR R-Loan @10
//~ ERROR R-OverflowFact @10
//~ UNCHECKED violation fact
struct V: forget copy { len: u32, cap: u32 }
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    let r = &v;
    if r.len < 10u32 { v.len = 4294967295u32; add_proved(r.len, 1u32) } else { 0u32 }
}
