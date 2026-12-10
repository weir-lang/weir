// corpus.md §5.R.7 A-par-width-const ✅ A `par` width that is a `const`: three branches, each adding its index to an atomic, so the read after the join is 3 on every path

// The width is evaluated once, before the branches (R-Par clause 3); the checker knows a `const` as its value, so it is at least 1.
//~ OUTCOME value 3
//~ EVERY value 3
const W: Int = 3;
effect Fan { tail op fill() -> Int; }
handler Fanout[th: Threads](out: Atomic[Int]) for Fan shared strict cross {
    tail fill() {
        par[th] i in 0..W { fetch_add(&self.out, i, SeqCst); () };
        atomic_load(&self.out, SeqCst)
    }
}
fn main[th: Threads]() -> Int { with f = Fanout[th](atomic(0)) { f.fill() } }
