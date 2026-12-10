// corpus.md §5.W.17 R-reflect-lit-may-be-enum ❌ W-FieldLoop

// `T { [f]: e }` needs `T` bounded `reflect struct(…)` or a concrete struct (W-FieldLoop clause 1): `T: reflect(Default)` admits enums, which no struct literal builds. Static only.
// --- shared setup ---
effect Default<Self_> { tail op default() -> Self_; }
// --- case ---
//~ ERROR W-FieldLoop @9
handler DeriveDefault<T: reflect(Default)> for Default<T> {
    tail default() { T { [f]: with h = canon Default<f> { h.default() } } }
}
fn main() -> Int { 0 }
