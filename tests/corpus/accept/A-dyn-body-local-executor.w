// corpus.md §5.W.18 A-dyn-body-local-executor ✅ R-dyn-body-migrates's neighbour: a `dyn` body that suspends on a `LocalExecutor` it installs
// `LocalExecutor` does not move the task, so the box is called while the exclusive `Trace` is held (decision 710).
//~ OUTCOME value 4
handler Trace[up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main[alloc: Alloc]() -> Int {
    with t = Trace[alloc] {
        let f = dyn[t] |c: Int| -> Int {
            with io = LocalExecutor { io.readable() };
            c
        };
        let r = f(4);
        destroy f;
        r
    }
}
