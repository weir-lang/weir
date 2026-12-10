// corpus.md §5.R.7 R-par-width-zero-facts ❌ R-EntryFact: a `par` whose width the facts place at 0 runs no branch, so the facts its branch index would contradict (`0 <= i < 0`) do not hold past it, and `pick(5, 3)` after it is not proved
//~ ERROR R-EntryFact @9
fn pick(i: Int, n: Int) -> Int requires i < n { i }
effect E { tail op get() -> Int; }
handler C[th: Threads] for E shared strict cross {
    tail get() {
        let w = 0;
        par[th] i in 0..w { () };
        pick(5, 3)
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
