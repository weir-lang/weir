// corpus.md §5.K.33 R-closure-cap-arg-moved ❌ R-Escape: an argument of a closure call moves what its capability argument depends on
// (kills `src/check/calls.rs:1563:12: delete ! in Checker<'p>::check_closure_call`) capability arguments of a closure with capability parameters are rechecked after its arguments run; `{ let t = s; t.v }` moves `s`, which `h` borrows.
//~ ERROR R-Escape @11
//~ ERROR R-Escape @12
//~ UNCHECKED violation object-liveness
struct S: forget { v: Int }
effect E { tail op get() -> Int; }
handler H(r: &S) for E { tail get() { self.r.v } }
fn main() -> Int {
    let s = S { v: 3 };
    let g = fn[e: E] |n: Int| -> Int { e.get() +% n };
    with h = H(&s) { g[h]({ let t = s; t.v }) }
}
