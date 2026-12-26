// corpus.md §5.K.208 R-overflow-fact-of-a-field-that-a-loop-adds-to ❌ R-OverflowFact: `v.len < 5` holds before the loop, and each turn adds one to `v.len`
// Found by breaking the self-hosted check: with a mutant of `bounded` (control.weir) it told otherwise, and no other case showed it.
//~ ERROR R-OverflowFact @9
//~ UNCHECKED outcome
struct V: forget copy { len: u32, cap: u32 }
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    if v.len < 5u32 {
        for zz in 0..2 { v.len = add_proved(v.len, 1u32); };
        0
    } else { 0 }
}
