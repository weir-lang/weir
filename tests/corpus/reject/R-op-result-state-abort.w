// corpus.md §5.P.2 R-op-result-state-abort ❌ R-HandOut

// `fallible get() { abort(&self.g) }`: the `abort` value fixes the answer type and becomes the `with`'s value, and it borrows the handler's state, which `finally` destroys. Reported in the clause, checked once. Unchecked, object-liveness monitor.
//~ ERROR R-HandOut @8
//~ UNCHECKED violation object-liveness
struct G: destruct { v: Int } drop { event("drop") }
effect E { fallible op get() -> Int; }
handler H(g: G) for E { fallible get() { abort(&self.g) } finally { let g = self.g; destroy g } }
fn main() -> Int {
    let r = with e = H(G { v: 5 }) { let n = e.get(); loop {} };
    r.v
}
