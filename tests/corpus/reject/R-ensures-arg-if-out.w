// corpus.md §5.W.3 R-ensures-arg-if-out ❌ R-EntryFact: as A-ensures-arg-if with the `else` branch 8: the argument's bounds put the ghost at most 8, so the result may be 8 and `array_get` into 8 elements is refused; run unchecked with `n = 30` it indexes 8 and fires the `fact` monitor (decision 9992)
//~ ERROR R-EntryFact @10
//~ UNCHECKED violation fact
fn idn(y: usize) -> usize { y }
fn upto(x: usize, m: usize) -> usize ensures result <= m { if x <= m { x } else { m } }
fn main() -> usize {
    let n = idn(30usize);
    let a = array_repeat(3usize, 8usize);
    let r = upto(9usize, if n < 8usize { n } else { 8usize });
    array_get(&a, r)
}
