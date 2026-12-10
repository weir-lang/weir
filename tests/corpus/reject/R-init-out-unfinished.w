// corpus.md §5.K.29 R-init-out-unfinished ❌ R-Init: an `&out` parameter that never gets `p.b` set
// Every path must initialise `*p`; this one sets only `p.a` and returns, so the return is R-Init (init.rs init_out_exit).
//~ ERROR R-Init @5
struct S: forget copy { a: Int, b: Int }
fn init(p: &out S) -> Unit { p.a = 4; }
fn main() -> Int {
    let s: S = uninit;
    init(&mut s);
    s.a +% 1
}
