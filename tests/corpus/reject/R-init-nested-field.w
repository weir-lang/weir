// corpus.md §5.K.29 R-init-nested-field ❌ R-Init: a field of a field of uninitialised storage written
// Only a whole field of `s` can be initialised first; `s.inner.x` writes inside a field that is not yet set (init.rs init_write field guard, `true` would accept it).
//~ ERROR R-Init @8
struct In: forget copy { x: Int }
struct Out: forget copy { inner: In, b: Int }
fn main() -> Int {
    let s: Out = uninit;
    s.inner.x = 1;
    0
}
