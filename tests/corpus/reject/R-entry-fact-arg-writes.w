// corpus.md §5.W.3 R-entry-fact-arg-writes ❌ R-EntryFact
// An argument stands for a term only when evaluating the arguments writes nothing: after the second argument sets `i` to 1, the callee still receives 7.
//~ ERROR R-EntryFact @10
//~ UNCHECKED violation fact
fn below(i: u32, pad: u32) -> u32 requires i < 3 {
    add_proved(i, 1u32)
}
fn main() -> u32 {
    let i = 7u32;
    below(i, { i = 1u32; 0u32 })
}
