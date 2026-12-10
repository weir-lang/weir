// corpus.md §5.L.8 A-finally-destroys-state ✅ As R-finally-skips-destruct with `finally` destroying `self.g`


//~ OUTCOME value 7
//~ TRACE drop
struct G: destruct { v: Int } drop { event("drop") }
effect Rd { tail op read() -> Int; }
handler H(g: G) for Rd { tail read() { self.g.v } finally { let g = self.g; destroy g } }
fn main() -> Int {
    with h = H(G { v: 7 }) { h.read() }
}
//| fn main() -> Int {
//|     with h = H(G { v: 7 }) { h.read() }
//| }
