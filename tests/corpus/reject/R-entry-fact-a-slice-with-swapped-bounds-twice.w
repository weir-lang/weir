// corpus.md §5.K.208 R-entry-fact-a-slice-with-swapped-bounds-twice ❌ R-EntryFact: a slice from 1 to 0 asks `1 <= 0`; the same call after it is told of once
// Found by breaking the self-hosted check: with a mutant of `Known::range` (fact.weir) it told otherwise, and no other case showed it.
//~ ERROR R-EntryFact @6
//~ UNCHECKED outcome
fn twice(b: &Slice u8) -> Int requires 2usize <= b.len {
    let v = slice(b, 1usize, 0);
    let w = slice(b, 1usize, 0);
    0
}
fn main() -> Int { 0 }
