// corpus.md §5.R.7 A-par-width-zero-runtime ✅ A `par` whose width is 0 at run time runs no branch and starts no thread; the clause goes on past it

// The checker cannot know the field's value, so it accepts the width and joins the path that skips the branches with the one that runs them (R-Par clause 3).
//~ OUTCOME value 10
//~ EVERY value 10
effect Fan { tail op fill() -> Int; }
handler Fanout[th: Threads](out: Atomic[Int], n: Int) for Fan shared strict cross {
    tail fill() {
        par[th] i in 0..self.n { fetch_add(&self.out, 1, SeqCst); () };
        atomic_load(&self.out, SeqCst) +% 10
    }
}
fn main[th: Threads]() -> Int { with f = Fanout[th](atomic(0), 0) { f.fill() } }
