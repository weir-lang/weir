// corpus.md §5.K.77 A-for-bound-lo-read-before-hi ✅ R-OverflowFact × W-For: a counted `for`'s lower bound is bound where it is read, so the upper bound writing its term leaves the bound's value known
// `lo` is `n`, 3, bound before `hi` sets `n` to 5: `<for lo>` keeps `= 3` though `n`'s facts go, so `i >= 3` proves `sub_proved(i, 3usize)` (decision 761; before it, `hi` writing anything dropped `lo`'s fact). The last iteration gives 8 − 3.
//~ OUTCOME value 5
fn main() -> usize {
    let n = 3usize;
    let s = 0usize;
    for i in n..{ n = 5usize; 9usize } {
        s = sub_proved(i, 3usize);
    };
    s
}
