// A `par` runs on threads whatever handler is installed outside its own: one whose clauses all run
// in place, `tail` or a `linear` clause ending in `resume`, or one holding its continuation in a
// queue. No suspension leaves a branch towards it.
// Replaces tests/native.rs `par_runs_on_threads_under_any_handler`.
effect Fan { tail op fill() -> Int; }
handler Fanout[th: Threads](out: Atomic[Int]) for Fan shared strict cross {
    tail fill() { par[th] i in 0..2 { fetch_add(&self.out, i, SeqCst); }; atomic_load(&self.out, SeqCst) }
}
effect T { linear op t() -> Unit; }
handler F(mut q: Queue[Unit, linear]) for T {
    linear t() cont k { push(self.q, k); let j = pop(self.q); resume j(()) }
    finally { drop_empty(self.q) }
}
fn main[th: Threads]() -> Int { with f = F(queue()) { with g = Fanout[th](atomic(0)) { f.t(); g.fill() } } }

//> outcome: value 1
//> trace:
