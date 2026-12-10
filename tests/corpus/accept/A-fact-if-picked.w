// corpus.md §5.W.1 A-fact-if-picked ✅ R-OverflowFact: `let w = if n == 0 { 1 } else { n }` is judged as `if n == 0 { w = 1 } else { w = n }`: each branch's path binds `w` to its value under what the condition tested there, and the join keeps `w ≠ 0`, so `div_proved(total, w)` needs no `Panic`; `w = if …` likewise (decision 9991)
// Clause 3: the `else` path has `n ≠ 0` and `w = n`, the `then` path `w = 1`; both entail `w ≠ 0`, which the join keeps (clause 6). Quotients 10, 2 and the clamped 7: 19.
//~ OUTCOME value 19
fn per(total: usize, n: usize) -> usize {
    let w = if n == 0usize { 1usize } else { n };
    div_proved(total, w)
}
fn clamp(n: usize) -> usize {
    let w = 0usize;
    w = if n < 8usize { n } else { 7usize };
    let a = array_repeat(1usize, 8usize);
    array_get(&a, w) +% 6usize
}
fn main() -> usize {
    let a = per(10usize, 0usize);
    let b = per(10usize, 5usize);
    a +% b +% clamp(30usize)
}
