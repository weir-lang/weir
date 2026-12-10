// corpus.md §5.L.5 R-finally-own-op-moved ❌ W-Move

// `finally[c]` moves `self.b` out, then performs `c.get()`, whose clause reads `self.b` (object-liveness monitor).
//~ ERROR W-Move @8
//~ UNCHECKED violation object-liveness
effect Get { tail op get() -> Int; }
struct B: destruct { n: Int } drop { event("b") }
handler H(b: B) for Get { tail get() { self.b.n } finally[c] { let x = self.b; destroy x; let y = c.get(); () } }
fn main() -> Unit { with d = H(B { n: 1 }) { let v = d.get(); () } }
//| handler H(b: B) for Get { tail get() { self.b.n } finally[c] { let x = self.b; destroy x; let y = c.get(); () } }
