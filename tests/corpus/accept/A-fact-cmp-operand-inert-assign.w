// corpus.md §5.W.1 A-fact-cmp-operand-inert-assign ✅ R-EntryFact: R-fact-cmp-operand-writes-assign's neighbour, whose right operand `eight(x)` writes nothing: `r = x` binds a value below 8 on the path, and the join with `r = 0` keeps `r < 8` (R-OverflowFact clauses 4, 6; decision 11978)
//~ OUTCOME value 3
fn idn(y: usize) -> usize { y }
fn eight(y: usize) -> usize ensures result == 8 { 8usize }
fn main() -> usize {
    let a = array_repeat(3usize, 8usize);
    let x = idn(0usize);
    let r = 0usize;
    if x < eight(x) { r = x } else { () };
    array_get(&a, r)
}
