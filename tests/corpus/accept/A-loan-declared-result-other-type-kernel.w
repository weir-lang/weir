// corpus.md §5.S A-loan-declared-result-other-type-kernel ✅ `peek -> &Int` of a handler whose only field is a `Bool` lends no state, so `bump` may run while `p` is held
// `declared_result` admits a borrow of the state only when a borrow the result may hold points at a type some field holds as a place (`state_lends`): `&Int` against `b: Bool` does not, so `p` holds no loan of `H` (R-HandOut clause 5, R-Loan; decision 647). Inside Kernel W (`stateLends`). Value 5.
//~ OUTCOME value 5
effect Rd { tail op peek(x: &Int) -> &Int; tail op bump() -> Unit; }
handler H(mut b: Bool) for Rd {
    tail peek(x: &Int) { x } tail bump() { self.b = true }
}
fn main() -> Int { let y = 5; with h = H(false) { let p = h.peek(&y); h.bump(); *p } }
