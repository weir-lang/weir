// corpus.md §5.W.1 A-fact-cmp-operand-inert-lt ✅ R-EntryFact: R-fact-cmp-operand-writes-lt's neighbour, whose right operand `five(x)` writes nothing, so the branch holds `x < 5` and `array_get(&a8, x)` is accepted (R-OverflowFact clause 4; decision 11978)
//~ OUTCOME value 3
fn idn(y: usize) -> usize { y }
fn five(y: usize) -> usize ensures result <= 5, result >= 5 { 5usize }
fn main() -> usize {
    let a8 = array_repeat(3usize, 8usize);
    let x = idn(0usize);
    if x < five(x) { array_get(&a8, x) } else { 0usize }
}
