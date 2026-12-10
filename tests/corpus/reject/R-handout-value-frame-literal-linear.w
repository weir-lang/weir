// corpus.md §5.O.2 R-handout-value-frame-literal-linear ❌ R-HandOut: R-handout-value-frame-literal-resume with a `linear` clause
// Decision 3661. Borrow-liveness monitor.
//~ ERROR R-HandOut @8
//~ UNCHECKED violation borrow-liveness
struct S: forget { a: &Int, b: Int }
effect P { linear op peek(x: &Int) -> Unit; }
handler H[al: Alloc] for P {
    linear peek(x: &Int) cont k { S { a: x, b: { let t = resume k(()); t.b } } }
}
fn main[al: Alloc]() -> Int {
    let y = 1;
    let r = with h = H[al] { let z = 5; h.peek(&z); S { a: &y, b: 0 } };
    *r.a
}
