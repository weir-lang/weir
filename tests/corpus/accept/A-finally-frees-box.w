// corpus.md §5.L.8 A-finally-frees-box ✅ `finally` destroys a `Box` field, reclaiming its storage through the `Free` in Δ_inst


//~ OUTCOME value 7
struct N: forget { v: Int }
effect Rd { tail op read() -> Int; }
handler H[fr: Free](b: Box[_] N) for Rd { tail read() { self.b.v } finally { let b = self.b; destroy b } }
fn main[alloc: Alloc, fr: Free]() -> Int {
    with h = H[fr](new[alloc] N { v: 7 }) { h.read() }
}
//| fn main[alloc: Alloc, fr: Free]() -> Int {
//|     with h = H[fr](new[alloc] N { v: 7 }) { h.read() }
//| }
