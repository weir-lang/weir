// corpus.md §5.L.8 R-handler-state-destruct ❌ W-ExplicitDrop

// Handler state dies with its `with`: a `destruct` field must be destroyed by `finally`, and `H` has none.
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct G: destruct { v: Int } drop { event("drop") }
effect Rd { tail op read() -> Int; }
handler H(g: G) for Rd { tail read() { self.g.v } }
fn main() -> Int {
    with h = H(G { v: 7 }) { h.read() }
}
//| fn main() -> Int {
//|     with h = H(G { v: 7 }) { h.read() }
//| }
