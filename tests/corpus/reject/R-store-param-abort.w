// corpus.md §5.L.3 R-store-param-abort ❌ R-Bound (decision 120: the abort path's R-Escape makes `t`'s bound `throw: terminal`, which the root `Throw` does not satisfy)

// The branch that stores a borrow of `q` through `s` then throws: the abort leaves `h` with the store in the caller's storage (borrow-liveness monitor).
//~ ERROR R-Bound @15
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn h[t: Throw](q: Int, s: &mut S) -> Int {
    if q <= 1 { () } else { s.r = &q; t.throw("x") };
    0
}
fn main() -> Int {
    let b = 2;
    let s = S { r: &b };
    with c = Catch { h[c](5, &mut s); () };
    *s.r
}
//| fn h[t: Throw](q: Int, s: &mut S) -> Int { if q <= 1 { () } else { s.r = &q; t.throw("x") }; 0 }
