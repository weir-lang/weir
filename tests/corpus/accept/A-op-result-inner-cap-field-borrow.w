// corpus.md §5.K.45 A-op-result-inner-cap-field-borrow ✅ R-Escape: an op of a handler may hand out what its Δ_inst capability's op returns of what that handler's fields borrow (`effect_lends`)
// `In.peek` declares `-> &{} Int` and returns `self.r`, a borrow `I`'s field holds: what the fields borrow, neither `I`'s state nor a Δ_inst state. `O.look` passes it on, which `declared_result` admits (R-HandOut clause 6, decision 647). Value 4.
//~ OUTCOME value 4
effect In { tail op peek() -> &{} Int; }
handler I(r: &Int) for In { tail peek() { self.r } }
effect Out { tail op look() -> &Int; }
handler O[i: In] for Out { tail look() { i.peek() } }
fn main() -> Int { let x = 4; with i = I(&x) { with o = O[i] { let p = o.look(); *p } } }
