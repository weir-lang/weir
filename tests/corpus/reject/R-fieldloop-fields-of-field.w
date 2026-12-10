// corpus.md §5.W.17 R-fieldloop-fields-of-field ❌ W-FieldLoop

// `f.fields()` names a field binder, not a variant binder of an enclosing loop (W-FieldLoop clause 1). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
// --- case ---
//~ ERROR W-FieldLoop @9
handler H<T: reflect struct(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) { comptime for f in fields<T>() { comptime for g in f.fields() { () } }; true }
}
fn main() -> Int { 0 }
