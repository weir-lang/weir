// corpus.md §5.W.1 R-fact-if-picked-out ❌ R-EntryFact: `let w = if n < 8 { n } else { 8 }` joins `w < 8` on one path with `w = 8` on the other, which keeps only `w <= 8`, so `array_get(&a, w)` into 8 elements is refused; run unchecked with `n = 9` it indexes 8 and fires the `fact` monitor (decision 9991)
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn idn(y: usize) -> usize { y }
fn main() -> usize {
    let n = idn(9usize);
    let w = if n < 8usize { n } else { 8usize };
    let a = array_repeat(3usize, 8usize);
    array_get(&a, w)
}
