// corpus.md §5.W.3 R-ensures-bound-side ❌ R-EnsureFact: `8 > result` puts `result` on the right, so the returned `bit_and(x, 15)` counts by its upper bound, 15, which does not entail it (its lower bound 0 would); run unchecked, `f(15)` indexes an 8-element array with 15
// The returned value stands for `result` as an argument does (R-EnsureFact clause 2, R-EntryFact clause 7): by the bound on the side the atom compares it from, whichever side of the atom `result` is written on.
//~ ERROR R-EnsureFact @6
//~ UNCHECKED violation fact
fn f(x: usize) -> usize ensures 8 > result {
    bit_and(x, 15usize)
}
fn main() -> usize {
    let a = array_repeat(3usize, 8usize);
    array_get(&a, f(15usize))
}
