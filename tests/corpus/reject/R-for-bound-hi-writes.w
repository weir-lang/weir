// corpus.md §5.W.1 R-for-bound-hi-writes ❌ R-OverflowFact: a counted `for`'s lower bound stands for a term only when evaluating the upper bound writes nothing
// `lo` is `n`, 0, and `hi` then sets `n` to 5: the loop counts from 0, so `i >= n` does not hold and `sub_proved(i, n)` has no fact; unchecked, the first iteration computes 0 − 5 and the `fact` monitor fires (decision 689).
//~ ERROR R-OverflowFact @9
//~ UNCHECKED violation fact
fn main() -> usize {
    let n = 0usize;
    let s = 0usize;
    for i in n..{ n = 5usize; 9usize } {
        s = sub_proved(i, n);
    };
    s
}
