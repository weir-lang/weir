// corpus.md §5.W.3 R-ensures-generic-mut-inline ❌ R-EntryFact: a generic callee writing through the `&mut T` it is handed (its footprint is not empty) changes a term, so its call is no argument that writes nothing: `need(f<usize>(&mut n, 0, 9), n)` reads `n` before the call wrote it and is refused (R-EntryFact clause 3); run unchecked, `need(7, 0)` fires the `fact` monitor
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn need(i: usize, n: usize) -> usize requires i < n { i }
fn idn(y: usize) -> usize { y }
fn f<T: copy>(t: &mut T, u: T, x: usize) -> usize ensures result < 8 { *t = u; if x < 8usize { x } else { 7usize } }
fn main() -> usize {
    let n = idn(8usize);
    if n == 8usize { need(f<usize>(&mut n, 0usize, 9usize), n) } else { 0usize }
}
