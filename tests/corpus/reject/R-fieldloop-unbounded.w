// corpus.md §5.W.17 R-fieldloop-unbounded ❌ W-FieldLoop

// `variants<T>()` of a `T` with no `reflect` bound: nothing promises `T` is a struct or enum (W-FieldLoop clause 1). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
// --- case ---
//~ ERROR W-FieldLoop @9
handler H<T> for Eq<T> {
    tail eq(__self: &T, o: &T) { comptime for v in variants<T>() { () }; true }
}
fn main() -> Int { 0 }
