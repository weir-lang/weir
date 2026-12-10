// corpus.md §5.W.8 R-init-partial-read ❌ R-Init: a field read before every field is initialised
// `s` is usable once every field is (design §5.7): reading `s.a` while `s.b` is unset is rejected; run unchecked, it reads `1` (no monitor: the interpreter materialises the struct on the first write).
//~ ERROR R-Init @8
struct S: forget copy { a: Int, b: Int }
fn main() -> Int {
    let s: S = uninit;
    s.a = 1;
    s.a
}
