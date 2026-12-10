// corpus.md §5.D.1 R-handler-region-field-owner-destroyed ❌ R-Escape
// A region-parameterised handler `H<r: region>(p: Ref[r] P)` depends on the owner of `r` that its constructor argument names (`check_with`); destroying that owner inside the `with` before performing `h.read()` is rejected (R-Escape; region-liveness monitor).
//~ ERROR R-Escape @13
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
effect Rd { tail op read() -> Int; }
handler H<r: region>(p: Ref[r] P) for Rd { tail read() { self.p.x } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    with h = H(p) {
        destroy a;
        h.read()
    }
}
