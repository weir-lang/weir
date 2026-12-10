// corpus.md §5.W.8 A-init-out-abort-plain ✅ R-Init: an `&out` argument set before an abort owes nothing on the abort path when it needs no destruction (`unwind "m"`)
// kills src/check/edges.rs:753:41 replace && with || (the abort-path owed check must not treat a plain `&out` target as owed when the callee has not yet written it).
//~ OUTCOME unwind "m"
fn set[t: Throw](p: &out Int) -> Unit { *p = 1; t.throw("m") }
fn main[t: Throw]() -> Int {
    let n: Int = uninit;
    set[t](&mut n);
    n
}
