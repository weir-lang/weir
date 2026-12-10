// corpus.md §5.W.3 R-ensures-arg-assigns ❌ R-EntryFact: an argument of `lim` assigns `m`, which the first argument named, so no atom of `lim`'s `ensures` is assumed after the call (R-EnsureFact clause 3) and `r` keeps no bound; run unchecked, `r` is 40 and indexes 2 elements
// Assumed over `m` read after the arguments, `result <= n` would say `r <= 1`: the callee received 40.
//~ ERROR R-EntryFact @10
//~ UNCHECKED violation fact
fn lim(n: usize, z: usize) -> usize ensures result <= n { n }
fn main() -> usize {
    let a = array_repeat(3usize, 2usize);
    let m = 40usize;
    let r = lim(m, { m = 1usize; 0usize });
    if m <= 1usize { array_get(&a, r) } else { 0usize }
}
