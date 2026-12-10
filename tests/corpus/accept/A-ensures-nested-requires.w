// corpus.md §5.W.3 A-ensures-nested-requires ✅ R-EnsureFact: `pick(9)` passed straight to `at`, whose `requires i <= 3` is judged where the arguments begin; the bound `pick`'s `ensures` gives its result, a ghost term, counts there too
// A ghost's value never changes, so what the arguments' evaluation proved of ghosts alone holds where they began (R-EnsureFact clause 4).
//~ OUTCOME value 3
fn pick(n: usize) -> usize ensures result <= 3 { if n <= 3usize { n } else { 3usize } }
fn at(i: usize, n: usize) -> usize requires i <= 3 { i }
fn main() -> usize {
    let m = 0usize;
    at(pick(9usize), m)
}
