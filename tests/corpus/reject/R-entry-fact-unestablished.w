// corpus.md §5.W.3 R-entry-fact-unestablished ❌ R-EntryFact
// `i < v.len` does not entail `i + 1 < v.len`: the call of `at` is rejected, and run unchecked it enters `at` with the fact false.
//~ ERROR R-EntryFact @12
//~ UNCHECKED violation fact
struct V: forget copy { len: u32, cap: u32 }
fn at(v: &V, i: u32) -> u32 requires i < v.len {
    add_proved(i, 1u32)
}
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    let i = 2u32;
    if i < v.len { at(&v, add_proved(i, 1u32)) } else { 0u32 }
}
