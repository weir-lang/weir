// corpus.md §5.V A-generic-free-home-cap-borrow ✅ R-DropRow
// `Free[home]` is `Free` of the type's own home, so it serves `T: drops {f}` as the argument of `&H<T>` whose `Box[home]` storage it frees (decision 432). kills src/check/mod.rs:865:68 `==`→`!=` (the `r == HOME` test), which would reject the home capability.
//~ OUTCOME value ()
struct P: forget { x: Int }
struct H<T>: destruct { b: Box[home] P, v: T }
fn peek<T: drops {f}>[f: Free[home]](x: &H<T>) -> Int { 0 }
fn main() -> Unit { () }
