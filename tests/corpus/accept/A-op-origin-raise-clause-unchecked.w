// corpus.md §5.K.33 A-op-origin-raise-clause-unchecked ✅ R-Escape: a `raise` clause's value is the `with`'s, not the op's result, so the op's declared `&{}` does not bound it
// (kills `src/check/handlers.rs:2238:59: replace && with || in Checker<'p>::check_clause`) Only `tail` and `fallible` clauses return to the perform; `raise pick` answers the `with` with `c.get()`, a borrow of the outer `C`'s state, which outlives the `with`. Value 7.
//~ OUTCOME value 7
effect Cell { tail op get() -> &Int; }
handler C(n: Int) for Cell { tail get() { &self.n } }
effect Pick { raise op pick() -> &{} Int; }
handler H[c: Cell] for Pick {
    raise pick() { c.get() }
}
fn main() -> Int {
    with c = C(7) {
        let r = with h = H[c] { h.pick() };
        *r
    }
}
