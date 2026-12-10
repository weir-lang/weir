// corpus.md §5.W.3 R-entry-fact-conditional-arg-upper ❌ R-EntryFact: `if a < 10 { a } else { 10 }` passed for `n` in `requires i < n` stands for its lower bounds, and it has none
// An argument that is no value of the fragment stands for its bounds on the side the atom compares it from (R-EntryFact clause 7): for the larger side of `<`, its lower bounds. Its upper bound `10` would prove `3 < n` for `n = 0`. Unchecked, `g` is entered with `3 < 0` and `fact` fires.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn g(i: usize, n: usize) -> usize requires i < n {
    i
}
fn f(a: usize) -> usize {
    g(3usize, if a < 10usize { a } else { 10usize })
}
fn main() -> usize {
    f(0usize)
}
