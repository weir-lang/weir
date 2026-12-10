// corpus.md §5.W.1 A-fact-ne-tightens-mirror ✅ R-OverflowFact: `n <= i` and, in the `else` of `i == n`, `i != n` give `n < i`, so `let d = sub_proved(i, n)` is at least 1 and `div_proved(100, d)` divides by no zero (R-OverflowFact clauses 13, 17)
//~ OUTCOME value 50
fn gap(i: usize, n: usize) -> usize {
    if n <= i {
        if i == n { 0usize } else {
            let d = sub_proved(i, n);
            div_proved(100usize, d)
        }
    } else { 0usize }
}
fn main() -> usize { gap(7usize, 5usize) }
