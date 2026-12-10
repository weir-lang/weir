// corpus.md §5.W.8 R-init-out-some-paths ❌ R-Init: an `&out` parameter left partly initialised on one path
// One path sets only `p.a`: the join is initialised differently, and the return leaves `*p` uninitialised; run unchecked, `main` reads the unset field.
//~ ERROR R-Init @6
//~ UNCHECKED ill-formed
struct S: forget copy { a: Int, b: Int }
fn init(p: &out S) -> Unit { if coin() { p.a = 4; p.b = 5; } else { p.a = 1; } }
fn main() -> Int {
    let s: S = uninit;
    init(&mut s);
    s.a +% s.b
}
