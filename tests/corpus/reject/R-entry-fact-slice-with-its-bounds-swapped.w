// corpus.md §5.K.208 R-entry-fact-slice-with-its-bounds-swapped ❌ R-EntryFact: `slice(b, 1, 0)` ends before it begins, which the length of `b` says nothing against
// Found by breaking the self-hosted check: with a mutant of `indexed` (prove.weir) it told otherwise, and no other case showed it.
//~ ERROR R-EntryFact @6
//~ UNCHECKED outcome
fn twice(b: &Slice u8) -> Int requires 2usize <= b.len {
    let v = slice(b, 1usize, 0);
    0
}
fn main() -> Int { 0 }
