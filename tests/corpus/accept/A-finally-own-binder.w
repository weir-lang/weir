// corpus.md §5.L.5 A-finally-own-binder ✅ W-Move

// `finally[c]` performs before moving `self.b`; the `with` binds the capability as `d`. `finally[c]` names the own capability; the `with` binds it as `d`, and the clause still has `self.b` when `finally` performs.
//~ OUTCOME value ()
//~ TRACE b, one
effect Get { tail op get() -> Int; }
struct B: destruct { n: Int } drop { event("b") }
handler H(b: B) for Get { tail get() { self.b.n } finally[c] { let y = c.get(); let x = self.b; destroy x; if y == 1 { event("one") } else { () } } }
fn main() -> Unit { with d = H(B { n: 1 }) { let v = d.get(); () } }
