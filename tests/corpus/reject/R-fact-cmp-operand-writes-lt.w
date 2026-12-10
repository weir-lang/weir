// corpus.md §5.W.1 R-fact-cmp-operand-writes-lt ❌ R-EntryFact: in `x < bump(&mut x)` the right operand writes `x` after the left one was read, so the branch learns nothing of `x` (R-OverflowFact clause 4) and `array_get(&a8, x)` is refused; run unchecked, `x` is 100 there and the `fact` monitor fires (decision 11978)
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn idn(y: usize) -> usize { y }
fn bump(p: &mut usize) -> usize ensures result <= 5, result >= 5 { *p = 100usize; 5usize }
fn main() -> usize {
    let a8 = array_repeat(3usize, 8usize);
    let x = idn(0usize);
    if x < bump(&mut x) { array_get(&a8, x) } else { 0usize }
}
