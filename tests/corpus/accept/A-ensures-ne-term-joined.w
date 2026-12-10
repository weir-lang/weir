// corpus.md §5.W.3 A-ensures-ne-term-joined ✅ R-EntryFact: on each path `r = f(…, n)` under `ensures result != n` records that `r` differs from `n` itself, the term the argument's ghost is pinned to, so the join keeps `r != n`, and `r <= n` beside it gives `r < n` (R-OverflowFact clauses 3, 6, 13): `need(r, n)` is accepted
//~ OUTCOME value 3
fn need(i: usize, n: usize) -> usize requires i < n { i }
fn f(x: usize, n: usize) -> usize ensures result != n { if x == n { if n == 0usize { 1usize } else { 0usize } } else { x } }
fn g(c: usize, n: usize) -> usize {
    let r = 0usize;
    if c < 4usize { r = f(c, n) } else { r = f(0usize, n) };
    if r <= n { need(r, n) } else { 0usize }
}
fn main() -> usize { g(3usize, 7usize) }
