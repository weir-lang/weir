// corpus.md §5.W.17 R-derive-default-terminates-struct ❌ R-Canon: a derived `Default` of a `terminates` trait is rejected even at a struct of scalars: a producer has no value to descend (decision 3815)
// A-derive-default-struct with `default` declared `terminates`. `DeriveDefault` installs `canon Default<f>`, which as far as the check knows is `DeriveDefault` again, and `default()` takes no `&Self` argument, so the edge is neither structural nor descending and the handler lies on a cycle that need not end (R-Canon clauses 6 and 9, reported through clause 3 at the `canon`). At `struct T { next: Box[heap] T }` the same handler runs forever, and the check reads the handler once over abstract field types, not per instance. Static only: at `Six` the run ends with value 6.
// --- shared setup ---
effect Default<Self_> { tail op default() -> Self_ terminates; }
handler DefInt for Default<Int> { tail default() { 1 } }
canon Default<Int> = DefInt;
handler DefBool for Default<Bool> { tail default() { true } }
canon Default<Bool> = DefBool;
handler DeriveDefault<T: reflect struct(Default)> for Default<T> {
    tail default() { T { [f]: with h = canon Default<f> { h.default() } } }
}
struct Six: forget copy { a: Int, b: Bool, c: Int, d: Int, e: Bool, g: Int }
// --- case ---
//~ ERROR R-Canon @15
canon Default<Six> = DeriveDefault<Six>;
fn main() -> Int {
    let s = with h = canon Default<Six> { h.default() };
    let n = s.a +% s.c +% s.d +% s.g;
    let n = if s.b { n +% 1 } else { n };
    if s.e { n +% 1 } else { n }
}
//| trait Default { fn default() -> Self terminates; }
//| impl DeriveDefault<T: reflect struct(Default)> Default for T {
//|     fn default() -> T { T { [f]: f::default() } }
//| }
//| impl Default for Six = DeriveDefault;
