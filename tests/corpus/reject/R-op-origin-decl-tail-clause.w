// corpus.md §5.K.33 R-op-origin-decl-tail-clause ❌ R-HandOut: a `tail` clause returning `y` for an op declared `-> &{x} Int`
// (kills `src/check/handlers.rs:2238:62: delete ! in Checker<'p>::check_clause`) A live `tail` clause's value is checked against the op's declared origins: `y` is not in `{x}`. The caller trusts `{x}` and keeps `r` past `w`'s scope (borrow-liveness monitor).
//~ ERROR R-HandOut @7
//~ UNCHECKED violation borrow-liveness
effect Pick { tail op pick(x: &Int, y: &Int) -> &{x} Int; }
handler H for Pick {
    tail pick(x: &Int, y: &Int) { y }
}
fn main() -> Int {
    let v = 5;
    let r = { let w = 7; with h = H { h.pick(&v, &w) } };
    *r
}
