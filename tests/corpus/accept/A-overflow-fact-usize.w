// corpus.md §5.W.1 A-overflow-fact-usize ✅ R-OverflowFact
// A pointer-width counter bounded by another `usize` local: `i < n` proves each `add_proved(i, 1usize)`, and the loop ends at 7.
//~ OUTCOME value 7
fn count(m: usize) -> usize {
    let n = m;
    let i = 0usize;
    loop {
        if i < n { i = add_proved(i, 1usize) } else { break }
    };
    i
}
fn main() -> usize {
    count(7usize)
}
