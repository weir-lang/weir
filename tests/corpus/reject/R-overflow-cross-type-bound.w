// corpus.md §5.K.27 R-overflow-cross-type-bound ❌ R-OverflowFact
// The bound `t ≥ 1099511627777` on an `Int` does not bound the `usize` local `i`, so `add_proved(i, 1usize)` is refused; unchecked, `i` at MAX overflows and the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn f(t: Int, i: usize) -> usize {
    if t >= 1099511627777 { if i <= 18446744073709551615usize { add_proved(i, 1usize) } else { 0usize } } else { 0usize }
}
fn main() -> usize {
    f(1099511627777, 18446744073709551615usize)
}
