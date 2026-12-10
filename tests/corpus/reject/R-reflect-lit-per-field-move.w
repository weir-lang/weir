// corpus.md §5.W.17 R-reflect-lit-per-field-move ❌ W-Move

// A reflected literal's field expression is checked as a field loop's body (W-FieldLoop clauses 3 and 5): destroying `g`, declared before the literal, in it moves `g` again for the next field; R-fieldloop-move-per-iteration's twin. Static only.
// --- shared setup ---
effect Default<Self_> { tail op default() -> Self_; }
struct G: destruct { n: Int } drop { event("g") }
// --- case ---
//~ ERROR W-Move @12
handler DeriveDefault<T: reflect struct(Default)> for Default<T> {
    tail default() {
        let g = G { n: 0 };
        T { [f]: { destroy g; with h = canon Default<f> { h.default() } } }
    }
}
fn main() -> Int { 0 }
