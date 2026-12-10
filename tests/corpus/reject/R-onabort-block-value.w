// corpus.md §5.M.2 R-onabort-block-value ❌ R-OnAbort

// An `on_abort` block is cleanup: it returns `()`. No monitor.
//~ ERROR R-OnAbort @9
struct Tx: linear {}
fn commit(t: Tx) -> Unit { discard t }
fn main[th: Throw]() -> Unit {
    let t = Tx {};
    let u = th.throw("x") on_abort { commit(t); 1 };
    commit(t)
}
