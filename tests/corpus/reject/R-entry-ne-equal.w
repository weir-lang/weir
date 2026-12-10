// corpus.md §5.K.28 R-entry-ne-equal ❌ R-EntryFact

// `requires i != 5u32` called with 5: false; unchecked, the `fact` monitor fires. The `!=` arm as `==` (interp 4550) would accept 5.
//~ ERROR R-EntryFact @7
//~ UNCHECKED violation fact
fn f(i: u32) -> u32 requires i != 5u32 { i }
fn main() -> u32 { f(5u32) }
