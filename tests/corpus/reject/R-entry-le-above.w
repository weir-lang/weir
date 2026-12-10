// corpus.md §5.K.28 R-entry-le-above ❌ R-EntryFact

// `requires i <= 5u32` called with 7: false; unchecked, the `fact` monitor fires. The `<=` arm as `>` (interp 4546) would accept 7.
//~ ERROR R-EntryFact @7
//~ UNCHECKED violation fact
fn f(i: u32) -> u32 requires i <= 5u32 { i }
fn main() -> u32 { f(7u32) }
