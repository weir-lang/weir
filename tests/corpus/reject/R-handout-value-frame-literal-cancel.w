// corpus.md §5.O.2 R-handout-value-frame-literal-cancel ❌ R-HandOut: a `once` clause's value, the `with`'s, is a literal whose first field borrows the perform site's frame and whose second cancels the continuation
// Decision 3661 (hole, found by review during the R-Escape simplification attempt, decision 3660). The literal's field `a: x` is evaluated before `cancel k` ends the frame and is not read after, so no use reports it; the clause's value was judged against the frame only while the frame was still owned (`clause_escape`'s `flow.get(f)`), the premise decision 3650 found false for hand-outs. The `with`'s value then reads `z`, a local of the cancelled body. Borrow-liveness monitor.
//~ ERROR R-HandOut @8
//~ UNCHECKED violation borrow-liveness
struct S: forget { a: &Int, b: Int }
effect P { once op peek(x: &Int) -> Unit; }
handler H for P {
    once peek(x: &Int) cont k { S { a: x, b: { cancel k; 1 } } }
}
fn main() -> Int {
    let y = 1;
    let r = with h = H { let z = 5; h.peek(&z); S { a: &y, b: 0 } };
    *r.a
}
