// corpus.md §5.K.208 R-entry-fact-of-a-sum-with-a-remainder ❌ R-EntryFact: `7 + 9 % 5` is an index past the array's 8, though each of its operands is one within
// Found by breaking the self-hosted check: with a mutant of `made` (value.weir) it told otherwise, and no other case showed it.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn main() -> usize {
    let x: usize = 7usize;
    let s = add_proved(x, rem_proved(9usize, 5usize));
    let t = array_repeat(1usize, 8usize);
    array_get(&t, s)
}
