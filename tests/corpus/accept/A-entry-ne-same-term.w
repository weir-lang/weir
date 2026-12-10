// corpus.md §5.W.3 A-entry-ne-same-term ✅ R-EntryFact: `k` and `k + 1`, and `1` and `2`, establish `requires i != j`
// Two sides over one term, or two constants, differ exactly where their offsets do, with no fact about the term; the result is 6.
//~ OUTCOME value 6
fn g(i: usize, j: usize) -> usize requires i != j {
    j
}
fn f[p: Panic](k: usize) -> usize {
    add[p](g(k, add[p](k, 1usize)), g(1usize, 2usize))
}
fn main[p: Panic]() -> usize {
    f[p](3usize)
}
