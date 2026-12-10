// corpus.md §5.K.45 A-op-result-inner-cap-outlives-with ✅ R-Escape: a result that may borrow only an installed Δ_inst capability's state outlives the outer `with`, since that state outlives it
// `o.look()` may borrow `I`'s state, found among the instances `o` reaches, so it is no loan of `O`'s own node (`op_deps`, R-HandOut clause 5, decision 647). Value 5.
//~ OUTCOME value 5
effect In { tail op peek() -> &Int; }
handler I(n: Int) for In { tail peek() { &self.n } }
effect Out { tail op look() -> &Int; }
handler O[i: In] for Out { tail look() { i.peek() } }
fn main() -> Int { with i = I(5) { let q = with o = O[i] { o.look() }; *q } }
