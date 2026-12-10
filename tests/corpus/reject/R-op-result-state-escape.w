// corpus.md §5.L.4 R-op-result-state-escape ❌ R-Escape

// `get` returns `&self.g`; the `with`'s value outlives the handler's state (object-liveness monitor). `get` returns a borrow of the handler's own field; `finally` destroys it, and the `with`'s value is read after.
//~ ERROR R-Escape @11
//~ ERROR R-Escape @12
//~ UNCHECKED violation object-liveness
struct G: destruct { v: Int } drop { event("drop") }
effect E { tail op get() -> &G; }
handler H(g: G) for E { tail get() { &self.g } finally { let g = self.g; destroy g } }
fn main() -> Int {
    let r = with e = H(G { v: 5 }) { e.get() };
    r.v
}
//| let r = with e = H(G { v: 5 }) { e.get() }; r.v
