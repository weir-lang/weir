// corpus.md §5.W.3 A-ensures-arg-if ✅ R-EnsureFact: an argument that is no value of the fragment stands, for the parameter an `ensures` atom names, for a fresh ghost within the argument's bounds: `upto(9, if n < 8 { n } else { 7 })` gives a result at most that ghost, so at most 7, and indexes 8 elements (decision 9992)
// Clause 3 with R-EntryFact clause 7's bounds: the conditional lies at most `7` on both paths (R-OverflowFact clause 19). Value 3.
//~ OUTCOME value 3
fn idn(y: usize) -> usize { y }
fn upto(x: usize, m: usize) -> usize ensures result <= m { if x <= m { x } else { m } }
fn main() -> usize {
    let n = idn(30usize);
    let a = array_repeat(3usize, 8usize);
    array_get(&a, upto(9usize, if n < 8usize { n } else { 7usize }))
}
