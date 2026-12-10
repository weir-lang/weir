// corpus.md §5.O.2 A-handout-value-literal-field-cancel ✅ R-handout-value-frame-literal-cancel's neighbour: the literal's borrow is the handler's field's, which outlives the `with`, and the frame is only read before `cancel`
// Decision 3661. Value 6.
//~ OUTCOME value 6
struct S: forget { a: &Int, b: Int }
effect P { once op peek(x: &Int) -> Unit; }
handler H(r: &Int) for P {
    once peek(x: &Int) cont k { S { a: self.r, b: { let n = *x; cancel k; n } } }
}
fn main() -> Int {
    let y = 1;
    let r = with h = H(&y) { let z = 5; h.peek(&z); S { a: &y, b: 0 } };
    *r.a +% r.b
}
