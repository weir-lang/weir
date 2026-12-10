// corpus.md §5.K.29 A-replace-mut-local ✅ `replace` takes an `&mut` local as its first argument
// `r` is an `&mut Int` local rather than a place expression: `replace(r, 7)` reads the held type through the borrow and returns the 3 that `x` held (builtins.rs check_replace).
//~ OUTCOME value 3
fn bump(r: &mut Int) -> Int { replace(r, 7) }
fn main() -> Int {
    let x = 3;
    bump(&mut x)
}
