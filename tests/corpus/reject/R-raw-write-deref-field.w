// corpus.md §5.K.28 R-raw-write-deref-field ❌ R-UnsafeScope, W-Type
// `(*w.inner).v = 1` writes a field of `C` reached through a `&mut` field of `B`, and `B` holds a raw pointer; outside `unsafe` the write is refused.
//~ ERROR R-UnsafeScope @8
//~ ERROR W-Type @8
struct C: forget { v: Int }
struct B: forget { p: Ptr[heap] Int, inner: &mut C }
fn g(w: &B) -> Unit {
    (*w.inner).v = 1;
}
fn main() -> Int {
    0
}
