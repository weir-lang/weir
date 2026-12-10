// corpus.md §5.O.2 A-clause-value-param-state ✅ R-clause-value-param's neighbour: beside a by-value parameter, the value borrows the handler's state or a field's referent
// Decision 3480. Both outlive the clause and the read inside the `with`. Value 12.
//~ OUTCOME value 12
effect P { tail op peek(x: Int) -> &Int; }
handler H(n: Int, r: &Int) for P { tail peek(x: Int) { if x > 2 { &self.n } else { self.r } } }
fn main() -> Int {
    let y = 5;
    with h = H(7, &y) { let p = h.peek(3); let a = *p; let q = h.peek(1); a +% *q }
}
