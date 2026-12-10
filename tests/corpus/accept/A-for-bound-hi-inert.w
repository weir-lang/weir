// corpus.md §5.W.1 A-for-bound-hi-inert ✅ R-OverflowFact: a counted `for`'s lower bound stands for its term when evaluating the upper bound writes nothing
// `hi` is `add_proved(n, 4usize)`, which writes nothing, so the lower bound is `n` and the binder is at least `n`: `sub_proved(i, n)` is accepted (decision 689). The last iteration gives 8 − 5.
//~ OUTCOME value 3
fn main() -> usize {
    let n = 5usize;
    let s = 0usize;
    for i in n..add_proved(n, 4usize) {
        s = sub_proved(i, n);
    };
    s
}
