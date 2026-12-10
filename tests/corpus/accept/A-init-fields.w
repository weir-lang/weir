// corpus.md §5.W.8 A-init-fields ✅ R-Init: a local initialised field by field
// `let s: S = uninit` declares storage; the second field write completes it, and only then is `s` read.
//~ OUTCOME value 3
struct S: forget copy { a: Int, b: Int }
fn main() -> Int {
    let s: S = uninit;
    s.a = 1;
    s.b = 2;
    s.a +% s.b
}
