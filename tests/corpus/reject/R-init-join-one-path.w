// corpus.md §5.K.29 R-init-join-one-path ❌ R-Init: a path that initialises a field joined with one that does not
// `s` has `a` set on one path only and `t` on the other only; the joins disagree and are R-Init (block.rs `join_uninit`, the `||` tests).
//~ ERROR R-Init @9
//~ ERROR R-Init @10
struct S: forget copy { a: Int, b: Int }
fn main() -> Int {
    let s: S = uninit;
    let t: S = uninit;
    if coin() { s.a = 1; } else { () };
    if coin() { () } else { t.a = 1; };
    0
}
