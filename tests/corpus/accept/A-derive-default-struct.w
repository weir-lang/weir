// corpus.md §5.W.17 A-derive-default-struct ✅ W-FieldLoop: a derived `Default` builds a six-field struct as a reflected literal, with no `uninit`

// `T { [f]: with h = canon Default<f> { h.default() } }` under `reflect struct(Default)` builds every field from its canonical `Default` (W-FieldLoop clause 5): the `Int` fields 1 and the `Bool` fields `true`. `main` adds the four `Int`s and counts the two `Bool`s: value 6.
// --- shared setup ---
effect Default<Self_> { tail op default() -> Self_; }
handler DefInt for Default<Int> { tail default() { 1 } }
canon Default<Int> = DefInt;
handler DefBool for Default<Bool> { tail default() { true } }
canon Default<Bool> = DefBool;
handler DeriveDefault<T: reflect struct(Default)> for Default<T> {
    tail default() { T { [f]: with h = canon Default<f> { h.default() } } }
}
struct Six: forget copy { a: Int, b: Bool, c: Int, d: Int, e: Bool, g: Int }
canon Default<Six> = DeriveDefault<Six>;
// --- case ---
//~ OUTCOME value 6
fn main() -> Int {
    let s = with h = canon Default<Six> { h.default() };
    let n = s.a +% s.c +% s.d +% s.g;
    let n = if s.b { n +% 1 } else { n };
    if s.e { n +% 1 } else { n }
}
//| trait Default { fn default() -> Self; }
//| impl DeriveDefault<T: reflect struct(Default)> Default for T {
//|     fn default() -> T { T { [f]: f::default() } }
//| }
