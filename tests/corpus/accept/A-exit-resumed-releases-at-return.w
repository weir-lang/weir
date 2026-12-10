// corpus.md §5.K.60 A-exit-resumed-releases-at-return ✅ R-Owner: a `return` out of a body a `once` clause resumed releases the function's arena at the `return`
// The `return` leaves the body `park`'s clause resumed: the clause's code after `resume` does not run, its frames unwind, and the exit continues past the `with`, releasing `s` as an exit from the `return` does (R-Owner clause 10; R-Edge at `resume`). The control-conformance oracle reads the release at the `return`, the point the body was left at, not at the `with` (decision 721). Trace empty.
//~ OUTCOME value 7
effect E {
    once op park(n: Int) -> Unit;
}
handler H[al: Alloc](n: Int) for E {
    once park(n: Int) cont k {
        let r = resume k(());
        r
    }
}
fn f[al: Alloc]() -> Int {
    let s = arena[al]();
    with h = H[al](0) {
        h.park(2);
        return 7
    }
}
fn main[al: Alloc]() -> Int { f[al]() }
