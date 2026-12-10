// corpus.md §5.O.2 A-abort-path-outer-local ✅ R-Escape

// As R-abort-path-copy-local with `x` declared outside the `with`: the abort does not unwind it (value 5). An abort unwinds only locals declared inside its `with`; `x` outlives it (R-Escape).
//~ OUTCOME value 5
effect E { fallible op f() -> Unit; }
handler Ab for E { fallible f() { abort(()) } }
fn main() -> Int {
    let y = 1;
    let q = &y;
    let x = 5;
    with h = Ab {
        { q = &x; h.f(); q = &y; () };
        ()
    };
    *q
}
