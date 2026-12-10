// corpus.md §5.W.3 R-ensures-param-offset ❌ R-EntryFact: `upto` ensures `result < n + 1`, so the call with `n = 4` bounds its result by 4, not 3: indexing a 4-element array with it is refused; run unchecked, `upto(30, 4)` returns 4
// An atom's constant on a parameter term rides on the ghost the call fixes for it (R-EnsureFact clause 3): the argument's own offset plus the atom's.
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
fn upto(x: usize, n: usize) -> usize ensures result < n + 1 {
    if x <= n { x } else { n }
}
fn main() -> usize {
    let a = array_repeat(3usize, 4usize);
    let r = upto(30usize, 4usize);
    array_get(&a, r)
}
