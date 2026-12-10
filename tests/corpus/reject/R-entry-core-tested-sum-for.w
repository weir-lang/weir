// corpus.md §5.W.3 R-entry-core-tested-sum-for ❌ R-EntryFact: `need(k +% d, p.n)` under `if k +% d < p.n`, a `for k` in the `if` reading its own `k` in its `k +% d`: the machine-applicable bind replaces the test and the argument, never the loop's copy, which names another `k`
//~ ERROR R-EntryFact @11
struct P: forget { n: usize }

fn need(i: usize, n: usize) -> usize requires i < n { i }

fn f(p: &P, k: usize, d: usize) -> usize {
    if k +% d < p.n {
        let t: usize = 0usize;
        for k in 0usize..2usize { t = k +% d };
        need(k +% d, p.n) +% t
    } else { 0usize }
}

fn main() -> usize {
    let p = P { n: 3usize };
    f(&p, 1usize, 1usize)
}
