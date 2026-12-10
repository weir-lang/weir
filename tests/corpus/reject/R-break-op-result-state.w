// corpus.md §5.U R-break-op-result-state ❌ R-Escape
//~ ERROR R-Escape @11
//~ ERROR R-Escape @12
//~ UNCHECKED violation object-liveness

// `break e.get()` crosses `with e = H(…)`, whose `finally` destroys `self.g`; `cross_with_exits` runs `with_exit` on the `break` value and rejects the escaping state borrow (R-Escape).
struct G: destruct { v: Int } drop { event("drop") }
effect E { tail op get() -> &G; }
handler H(g: G) for E { tail get() { &self.g } finally { let g = self.g; destroy g } }
fn main() -> Int {
    let r = loop { with e = H(G { v: 5 }) { break e.get() } };
    r.v
}
