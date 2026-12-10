// corpus.md §5.T R-match-arm-abort-copy ❌ R-Escape
//~ ERROR R-Escape @14
//~ UNCHECKED violation borrow-liveness
enum E: forget { V(Int), W }
effect AbE { fallible op f() -> Unit; }
handler Ab for AbE { fallible f() { abort(()) } }
fn main() -> Int {
    let y = 1;
    let q = &y;
    with h = Ab {
        let s = V(5);
        match &s { V(p) => { q = p; h.f(); q = &y; () }, W => () }
    };
    *q
}
