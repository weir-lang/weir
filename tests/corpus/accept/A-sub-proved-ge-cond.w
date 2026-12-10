// corpus.md §5.K.27 A-sub-proved-ge-cond ✅ R-OverflowFact
// `n >= a` is read as `a ≤ n` by `compared` (a `Cond` node, decision 730), so `sub_proved(n, a)` is accepted in the then-branch; the result is 2.
//~ OUTCOME value 2
fn f(a: u32, n: u32) -> u32 {
    if n >= a { sub_proved(n, a) } else { 0u32 }
}
fn main() -> u32 {
    f(3u32, 5u32)
}
