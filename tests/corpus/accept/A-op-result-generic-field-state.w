// corpus.md §5.K.45 A-op-result-generic-field-state ✅ R-Escape: a generic handler's op may hand out a borrow of a field whose type is the handler's type parameter: such a field may be of any type the result's borrow points at
// `state_lends` admits the state when a field's place is a type parameter and the result holds a borrow (R-HandOut clause 5, decision 647). Value 3.
//~ OUTCOME value 3
effect Get<T> { tail op get() -> &T; }
handler H<T: copy>(x: T) for Get<T> { tail get() { &self.x } }
fn main() -> Int { with h = H<Int>(3) { let p = h.get(); *p } }
