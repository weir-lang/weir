// corpus.md §5.W.1 R-fact-cmp-operand-writes-assign ❌ R-EntryFact: `if x < eight(&mut x) { r = x }` binds `r` to the `x` the right operand wrote, which the branch knows nothing of (R-OverflowFact clause 4), so `array_get(&a, r)` is refused; run unchecked, `r` is 100 and the `fact` monitor fires (decision 11978)
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
fn idn(y: usize) -> usize { y }
fn eight(p: &mut usize) -> usize ensures result == 8 { *p = 100usize; 8usize }
fn main() -> usize {
    let a = array_repeat(3usize, 8usize);
    let x = idn(0usize);
    let r = 0usize;
    if x < eight(&mut x) { r = x } else { () };
    array_get(&a, r)
}
