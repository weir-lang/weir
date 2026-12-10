// corpus.md §5.L.8 R-finally-skips-destruct ❌ W-ExplicitDrop

// `finally` must consume every field that needs destruction, not only the linear ones.
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct G: destruct { v: Int } drop { event("drop") }
effect Rd { tail op read() -> Int; }
handler H(g: G) for Rd { tail read() { self.g.v } finally { event("fin") } }
fn main() -> Int {
    with h = H(G { v: 7 }) { h.read() }
}
//| fn main() -> Int {
//|     with h = H(G { v: 7 }) { h.read() }
//| }
