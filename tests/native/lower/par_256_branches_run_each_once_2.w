// A `par` of up to `MAX_PAR_BRANCHES` (256) branches runs each branch once, threaded and under
// `--sequential-par`, its width a literal or a handler field.
// Replaces tests/native.rs `par_256_branches_run_each_once`.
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
    with f = Fanout[th](atomic(0), 256) { f.fill() }
}

//> outcome: value 32640
//> trace:
