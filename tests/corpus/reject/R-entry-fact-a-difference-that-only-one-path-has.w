// corpus.md §5.K.208 R-entry-fact-a-difference-that-only-one-path-has ❌ R-EntryFact: `r` differs from `n` where `f` gave it, and may be `n` where it is still 0; `r <= n` alone is not `r < n`
// Found by breaking the self-hosted check: with a mutant of `Known::unequal_on` (fact.weir) it told otherwise, and no other case showed it.
//~ ERROR R-EntryFact @10
//~ UNCHECKED outcome
fn need(i: usize, n: usize) -> usize requires i < n { 0 }
fn f(x: usize, n: usize) -> usize ensures result != n { if x == n { if n == 0usize { 1usize } else { 0 } } else { x } }
fn g(c: usize, n: usize) -> usize {
    let r = 0usize;
    if c < 4usize { r = f(c, n) } else {};
    if r <= n { need(r, n) } else { 0 }
}
fn main() -> usize { 0 }
