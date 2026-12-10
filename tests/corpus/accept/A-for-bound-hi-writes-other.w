// corpus.md §5.K.77 A-for-bound-hi-writes-other ✅ R-OverflowFact × W-For: an upper bound that writes another local keeps the lower bound's term
// `hi` writes `m`, not `n`, so `i >= n` holds in the body and `sub_proved(i, n)` is accepted (decision 761; R-for-bound-hi-writes is the neighbour where `hi` writes `n`). The last iteration gives 8 − 5.
//~ OUTCOME value 3
fn main() -> usize {
    let n = 5usize;
    let m = 0usize;
    let s = 0usize;
    for i in n..{ m = 1usize; 9usize } {
        s = sub_proved(i, n);
    };
    s
}
