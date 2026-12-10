// corpus.md §5.K.28 R-raw-write-deref-type ❌ R-UnsafeScope
// `(*w).q.v = 1` writes a field of `C`, which holds a raw pointer, reached through a dereference of `w`; the struct is found from the dereferenced type, and outside `unsafe` the write is refused.
//~ ERROR R-UnsafeScope @7
struct C: forget { p: Ptr[heap] Int, v: Int }
struct B: forget { q: C }
fn g(w: &mut B) -> Unit {
    (*w).q.v = 1;
}
fn main() -> Int {
    0
}
