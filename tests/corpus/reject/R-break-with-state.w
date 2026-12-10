// corpus.md §5.U R-break-with-state ❌ R-Escape
//~ ERROR R-Escape @13
//~ ERROR R-Escape @14
//~ UNCHECKED violation object-liveness

// `q = e.get()` inside `with e = H(…)` borrows `H`'s state, then `break` crosses the `with`: `cross_with_exits` runs `with_exit`, rejecting the outliving local `q` that depends on `H`'s state (R-Escape).
struct G: destruct { v: Int } drop { event("drop") }
effect E { tail op get() -> &G; }
handler H(g: G) for E { tail get() { &self.g } finally { let g = self.g; destroy g } }
fn main() -> Int {
    let d = G { v: 1 };
    let q = &d;
    loop { with e = H(G { v: 5 }) { q = e.get(); break } };
    let v = q.v;
    destroy d;
    v
}
