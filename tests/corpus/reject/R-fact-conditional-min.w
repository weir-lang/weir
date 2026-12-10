// corpus.md §5.W.1 R-fact-conditional-min ❌ R-OverflowFact: `if i < j { i } else { j }` is at most `i` and `j` but at least neither, so `sub_proved(k, i)` is unproved
// Clause 19 keeps a lower bound of a conditional only where both branches entail it: the `then` branch's `i` is at least `i`, the `else` branch's `j` is not. Unchecked, `min(5, 3) − 5` overflows and fires `fact`.
//~ ERROR R-OverflowFact @7
//~ UNCHECKED violation fact
fn gap(i: usize, j: usize) -> usize {
    let k = if i < j { i } else { j };
    sub_proved(k, i)
}
fn main() -> usize {
    gap(5usize, 3usize)
}
