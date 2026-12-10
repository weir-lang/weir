// corpus.md §5.O.2 R-handout-value-frame-literal-resume ❌ R-HandOut: R-handout-value-frame-literal-cancel with a non-tail `resume` in the second field
// Decision 3661. The resumed body finishes inside `resume`, so its frame, where `x` points, is gone before the literal is the `with`'s value. Borrow-liveness monitor.
//~ ERROR R-HandOut @8
//~ UNCHECKED violation borrow-liveness
struct S: forget { a: &Int, b: Int }
effect P { once op peek(x: &Int) -> Unit; }
handler H[al: Alloc] for P {
    once peek(x: &Int) cont k { S { a: x, b: { let t = resume k(()); t.b } } }
}
fn main[al: Alloc]() -> Int {
    let y = 1;
    let r = with h = H[al] { let z = 5; h.peek(&z); S { a: &y, b: 0 } };
    *r.a
}
