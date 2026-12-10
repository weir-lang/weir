// corpus.md §5.U R-return-mut-param-local ❌ R-Store
//~ ERROR R-Store @8
//~ UNCHECKED violation borrow-liveness

// `f` stores a borrow of its local `x` through `&mut &Int` parameter `m` and `return`s: `return` joins `check_fn_body`'s exits for the `&mut` parameter check (R-Store).
fn f(m: &mut &Int) -> Unit {
    let x = 5;
    *m = &x;
    return ()
}
fn main() -> Int {
    let y = 1;
    let r = &y;
    f(&mut r);
    *r
}
