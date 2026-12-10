// corpus.md §5.W.1 A-fact-operand-range-target-bounded ✅ R-OverflowFact: an operation operand of `usize` whose own bounds keep the result in range on every target
// R-fact-operand-range-target-term's and -flip's neighbours (hole 4560): `a - b` is at most `a`, and `a < t` keeps `a + 1 <= t` (line 5); the remainder by `b <= 2^32` is at most `2^32 - 1`, so `(2^32 - 1) - rem` is at least `0` (line 8). `f(9, 4, 10)` is 6 and `g(2^32 + 4, 2^32)` is `2^32 - 5`: 4294967297.
//~ OUTCOME value 4294967297
fn f(a: usize, b: usize, t: usize) -> usize requires b <= a, a < t {
    add_proved(sub_proved(a, b), 1usize)
}
fn g(a: usize, b: usize) -> usize requires 0usize < b, b <= 4294967296usize {
    sub_proved(4294967295usize, rem_proved(a, b))
}
fn main() -> Int { wrap<usize, Int>(f(9usize, 4usize, 10usize)) +% wrap<usize, Int>(g(4294967300usize, 4294967296usize)) }
