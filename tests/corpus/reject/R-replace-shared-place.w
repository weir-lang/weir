// corpus.md §5.W.7 R-replace-shared-place ❌ W-Type: `replace` needs a `&mut` place, and `&x` is shared
// `replace` writes through its first argument, so a shared borrow of `x` is rejected.
//~ ERROR W-Type @6
fn main() -> Int {
    let x = 3;
    let old = replace(&x, 7);
    old
}
