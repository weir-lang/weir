// corpus.md §5.K.14 A-op-result-out-param ✅ Storing a capability's op result through an `&mut` parameter stores a borrow of the caller's instance, which outlives the call

// (kills `src/check/driver.rs:805:75: replace || with && in Checker<'p>::check_fn_body`)
//~ OUTCOME value 5
effect Rd { tail op peek() -> &Int; }
handler H(n: Int) for Rd { tail peek() { &self.n } }
fn put[h: Rd](out: &mut &Int) -> Unit { *out = h.peek() }
fn main() -> Int { with h = H(5) { let z = 0; let q = &z; put[h](&mut q); *q } }
//| effect Rd { tail op peek() -> &Int; }
//| handler H(n: Int) for Rd { tail peek() { &self.n } }
//| fn put[h: Rd](out: &mut &Int) -> Unit { *out = h.peek() }
//| fn main() -> Int { with h = H(5) { let z = 0; let q = &z; put[h](&mut q); *q } }
