// corpus.md §5.K.30 R-fact-field-whole-assign ❌ R-OverflowFact: assigning the whole struct forgets the fact on its field
// kills src/check/facts.rs:872:16 `!` deletion and 872:59 `||` -> `&&`: a whole-local assignment kills the owned field fact `v.len`.
//~ ERROR R-OverflowFact @10
//~ UNCHECKED violation fact
struct V: forget copy { len: u32, cap: u32 }
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    if v.len < 10u32 {
        v = V { len: 4294967295u32, cap: 10u32 };
        add_proved(v.len, 1u32)
    } else { 0u32 }
}
