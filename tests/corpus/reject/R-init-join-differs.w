// corpus.md §5.W.8 R-init-join-differs ❌ R-Init: two paths initialising different fields
// No runtime flag records which field a path set, so the paths must agree.
//~ ERROR R-Init @7
struct S: forget copy { a: Int, b: Int }
fn main() -> Int {
    let s: S = uninit;
    if coin() { s.a = 1; } else { s.b = 2; };
    0
}
