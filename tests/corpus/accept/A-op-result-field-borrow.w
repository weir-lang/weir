// corpus.md §5.L.4 A-op-result-field-borrow ✅ R-Escape

// `peek` returns `self.r`, a borrow of `x`: the result outlives the instance, not `x`. `peek` returns the borrow `self.r` holds, a borrow of `x`: the `with`'s value outlives the instance but not `x`.
effect Rd { tail op peek() -> &Int; }
handler H(r: &Int) for Rd { tail peek() { self.r } }
fn main() -> Int { let x = 5; let p = with h = H(&x) { h.peek() }; *p }
//| let p = with h = H(&x) { h.peek() }; *p
