// corpus.md §5.W.8 A-init-out-param ✅ R-Init: an `&out` parameter initialised by its callee
// `init` must initialise `*p` on every path; after the call, `s` is initialised.
//~ OUTCOME value 9
struct S: forget copy { a: Int, b: Int }
fn init(p: &out S) -> Unit { p.a = 4; p.b = 5; }
fn main() -> Int {
    let s: S = uninit;
    init(&mut s);
    s.a +% s.b
}
