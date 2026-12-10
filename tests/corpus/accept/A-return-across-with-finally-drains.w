// corpus.md §5.U A-return-across-with-finally-drains ✅ R-With
//~ OUTCOME value 42
//~ TRACE body, fin

// `return 42` inside a `with` body runs `finally` before returning from `f`, and `check_exit_path` preserves `state.owners` across `loop { break }` for local queues.
effect E { tail op ping() -> Unit; once op park() -> Unit; }
handler H[al: Alloc](n: Int) for E {
    tail ping() { event("body") }
    once park() cont k {
        let q: Queue[Unit, once] = queue();
        push(q, k);
        loop { break };
        let j = pop(q);
        resume j(());
        drop_empty(q)
    }
    finally { event("fin") }
}
fn f[al: Alloc]() -> Int {
    with h = H[al](0) {
        h.ping();
        return 42
    }
}
fn main[al: Alloc]() -> Int { f[al]() }
