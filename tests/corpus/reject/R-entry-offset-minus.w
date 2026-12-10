// corpus.md §5.K.28 R-entry-offset-minus ❌ R-EntryFact

// `requires i + 1u32 < 3u32` called with 3: 4 < 3 is false; unchecked, the `fact` monitor fires. A `-` for the offset (interp 4541) would take 2 < 3 and miss it.
//~ ERROR R-EntryFact @7
//~ UNCHECKED violation fact
fn f(i: u32) -> u32 requires i + 1u32 < 3u32 { i }
fn main() -> u32 { f(3u32) }
