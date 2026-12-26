// A handler whose clause holds a `par` keeps it on one thread only for a handler outside it
// that drives (`FnBuilder::note_par_handler`): one whose clauses all run in place is no drive,
// whether `tail` or a `linear` clause ending in `resume`, while one holding its continuation in
// a queue is named.
// Replaces tests/native.rs `par_kept_on_one_thread_only_by_a_driving_handler`.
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
