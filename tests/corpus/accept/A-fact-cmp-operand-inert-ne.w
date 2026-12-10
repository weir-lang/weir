// corpus.md §5.W.1 A-fact-cmp-operand-inert-ne ✅ R-EntryFact: R-fact-cmp-operand-writes-ne's neighbour, whose right operand `eight(x)` writes nothing: its `else` holds `x != 8`, which `x <= 8` tightens to `x < 8` (R-OverflowFact clauses 4, 13; decision 11978)
//~ OUTCOME value 3
fn idn(y: usize) -> usize { y }
fn eight(y: usize) -> usize ensures result == 8 { 8usize }
fn main() -> usize {
    let a = array_repeat(3usize, 8usize);
    let x = idn(0usize);
    if x == eight(x) { 0usize } else { if x <= 8usize { array_get(&a, x) } else { 0usize } }
}
