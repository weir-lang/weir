// corpus.md §5.L.8 R-finally-destroys-one-branch ❌ W-ExplicitDrop

// `finally` destroys `self.g` on one path only.
//~ ERROR W-ExplicitDrop @10
//~ UNCHECKED violation explicit-drop
struct G: destruct { v: Int } drop { event("drop") }
effect Rd { tail op read() -> Int; }
handler H(g: G) for Rd {
    tail read() { self.g.v }
    finally { if coin() { let g = self.g; destroy g } else { () } }
}
fn main() -> Int {
    with h = H(G { v: 7 }) { h.read() }
}
//|     tail read() { self.g.v }
//|     finally { if coin() { let g = self.g; destroy g } else { () } }
//| }
//| fn main() -> Int {
//|     with h = H(G { v: 7 }) { h.read() }
//| }
