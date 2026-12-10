// corpus.md §5.L.8 R-handler-state-box ❌ W-ExplicitDrop

// A `Box` field's storage must be reclaimed (free⟨r⟩) by `finally`.
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct N: forget { v: Int }
effect Rd { tail op read() -> Int; }
handler H(b: Box[_] N) for Rd { tail read() { self.b.v } }
fn main[alloc: Alloc]() -> Int {
    with h = H(new[alloc] N { v: 7 }) { h.read() }
}
//| fn main[alloc: Alloc]() -> Int {
//|     with h = H(new[alloc] N { v: 7 }) { h.read() }
//| }
