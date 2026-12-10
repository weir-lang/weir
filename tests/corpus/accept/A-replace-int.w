// corpus.md §5.W.7 A-replace-int ✅ `replace` stores through `&mut Int` and returns the old value
// `replace(&mut x, 7)` returns the 3 that `x` held and leaves 7 in `x`.
//~ OUTCOME value 10
fn main() -> Int {
    let x = 3;
    let old = replace(&mut x, 7);
    old +% x
}
