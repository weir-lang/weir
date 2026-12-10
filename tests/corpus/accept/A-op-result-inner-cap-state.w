// corpus.md §5.K.45 A-op-result-inner-cap-state ✅ R-Escape: an op of a handler may hand out the borrow its Δ_inst capability's op returns of that handler's state (`effect_lends`), so the outer clause exceeds nothing
// `In.peek` returns `&self.n`, which may borrow `I`'s state; `O.look` returns `i.peek()`, which `declared_result` admits as a Δ_inst state (R-HandOut clause 5, decision 647). Value 5.
//~ OUTCOME value 5
effect In { tail op peek() -> &Int; }
handler I(n: Int) for In { tail peek() { &self.n } }
effect Out { tail op look() -> &Int; }
handler O[i: In] for Out { tail look() { i.peek() } }
fn main() -> Int { with i = I(5) { with o = O[i] { let p = o.look(); *p } } }
