// corpus.md §5.W.1 R-fact-cmp-operand-writes-ne ❌ R-EntryFact: in `x == eight(&mut x)` the right operand writes `x`, so its `else` learns no `x != 8` and `x <= 8` alone does not give `x < 8` (R-OverflowFact clauses 4, 13): `array_get(&a, x)` is refused; run unchecked, `x` is 8 there and the `fact` monitor fires (decision 11978)
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn idn(y: usize) -> usize { y }
fn eight(p: &mut usize) -> usize ensures result == 8 { *p = 8usize; 8usize }
fn main() -> usize {
    let a = array_repeat(3usize, 8usize);
    let x = idn(0usize);
    if x == eight(&mut x) { 0usize } else { if x <= 8usize { array_get(&a, x) } else { 0usize } }
}
