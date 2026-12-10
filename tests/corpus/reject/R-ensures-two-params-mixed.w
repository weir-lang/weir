// corpus.md §5.W.3 R-ensures-two-params-mixed ❌ R-EntryFact: `pick` returns at least `lo` and below `hi`, and the call passes `lo = 2`, `hi = 8`; that bounds the result by 8, not 2, so indexing a 2-element array with it is refused; run unchecked, the index is 7
// The neighbour of A-ensures-two-params: each atom is assumed over the ghost of the term it names, never another parameter's (R-EnsureFact clause 3).
//~ ERROR R-EntryFact @13
//~ UNCHECKED violation fact
fn pick(x: usize, lo: usize, hi: usize) -> usize requires lo < hi ensures result >= lo, result < hi {
    if x < lo { lo } else { if x < hi { x } else { sub_proved(hi, 1usize) } }
}
fn main() -> usize {
    let a = array_repeat(3usize, 2usize);
    let lo = 2usize;
    let hi = 8usize;
    let r = pick(30usize, lo, hi);
    array_get(&a, r)
}
