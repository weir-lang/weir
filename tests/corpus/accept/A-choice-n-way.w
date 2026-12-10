// corpus.md §5.R.8 A-choice-n-way ✅ `choice(n)` is a choice point with `n` answers, `0..n` in that order: `weir run` takes 0, `weir explore` meets each once; `choice(1)`, `choice(0)` and a negative count answer 0 and make no choice, and `coin()` is the two-way case
// Decision 4000: the n-way choice built-in (core.md §4 `choice`). Three answers of `choice(3)` times the two of `coin()`: six paths and six outcomes, where the counts at most 1 add none.
//~ OUTCOME value 0
//~ OUTCOMES value 0 | value 1 | value 10 | value 11 | value 20 | value 21
fn main() -> Int {
    let a = choice(3);
    let b = choice(1) +% choice(0) +% choice(0 -% 4);
    let c = if coin() { 1 } else { 0 };
    a *% 10 +% b +% c
}
