// corpus.md §5.K.29 A-init-join-complete-one-path ✅ R-Init: a join where one path completes `s` and the other leaves it untouched
// Neither path has a field set on its own, so the join is no R-Init: the paths agree on an empty set of fields, and `s` is never read (block.rs `join_uninit`, the `set` tests).
//~ OUTCOME value 0
struct S: forget copy { a: Int, b: Int }
fn main() -> Int {
    let s: S = uninit;
    if coin() { s.a = 1; s.b = 2; } else { () };
    0
}
