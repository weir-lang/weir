// corpus.md §5.K.196 A-mut-gate-held-borrow-payload-two-borrows ✅ R-Store: A-mut-gate-held-borrow-payload-concrete with a second payload of another borrow type: each borrow position behind `v` has a stand-in of its own, typed by its borrow (statement E), so what `r` points to is an `Int`, which holds no borrow, and the call storing `&y`'s value through it stores no borrow
// Was R-Store @10, a precision boundary (decision 4572 typed the storage behind a payload by a borrow only when every borrow its declaration holds is that one type); unchecked, the program ends with value 5 (decision 7131). Value 5.
//~ OUTCOME value 5
enum Opt2: forget { Has(&mut Int), Two(&Int), No }
fn put(p: &mut Int, q: &Int) -> Unit { *p = *q }
fn f(v: &mut Opt2) -> Int {
    match &mut *v {
        Has(r) => {
            let y = 5;
            put(&mut **r, &y);
            0
        },
        Two(_) => 0,
        No => 0,
    }
}
fn main() -> Int {
    let x = 1;
    let o = Has(&mut x);
    f(&mut o);
    x
}
