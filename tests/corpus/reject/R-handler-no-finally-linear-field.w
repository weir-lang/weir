// corpus.md §5.M.2 R-handler-no-finally-linear-field ❌ R-Linear

// R-finally-linear-state without `finally`: nothing ever consumes the linear field `x`, so the `with`'s exit loses it (linear monitor). Kernel W₄ (decision 532): `check₂` requires every field of a handler without `finally` to be droppable.
//~ ERROR R-Linear @8
//~ UNCHECKED violation linear
struct L: linear {}
effect E { tail op get() -> Int; }
handler H(x: L) for E {
    tail get() { 1 }
}
fn main() -> Int {
    with h = H(L {}) { h.get() }
}
