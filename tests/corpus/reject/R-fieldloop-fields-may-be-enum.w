// corpus.md §5.W.17 R-fieldloop-fields-may-be-enum ❌ W-FieldLoop

// `fields<T>()` ranges over a struct's one variant; `T: reflect(Eq)` admits enums (W-FieldLoop clause 1, decision 500). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
// --- case ---
//~ ERROR W-FieldLoop @9
handler H<T: reflect(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) { comptime for f in fields<T>() { () }; true }
}
fn main() -> Int { 0 }
