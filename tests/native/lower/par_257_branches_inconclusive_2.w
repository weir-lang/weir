// A `par` wider than 256 branches ends the run `inconclusive` in the interpreter
// (`Limit::Threads`) and natively, threaded or not, whether its width is a literal or a value.
// Replaces tests/native.rs `par_257_branches_inconclusive`.
effect Fan { tail op fill() -> Int; }
handler Fanout[th: Threads](out: Atomic[Int], n: Int) for Fan shared strict cross {
    tail fill() {
        par[th] i in 0..self.n {
            fetch_add(&self.out, i, SeqCst);
        };
        atomic_load(&self.out, SeqCst)
    }
}
fn main[th: Threads]() -> Int {
    with f = Fanout[th](atomic(0), 257) { f.fill() }
}

//> outcome: inconclusive (threads limit exhausted)
//> trace:
