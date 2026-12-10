// corpus.md §5.K.196 A-mut-gate-held-borrow-payload-concrete ✅ R-Store: A-mut-gate-held-borrow-payload monomorphised by hand: the payload's borrow is written in the enum's declaration, not as a type argument, and the storage behind it is still typed by that one borrow, an `Int`, which holds no borrow (decision 4572)
// (`tests/metamorphic.rs` `hand_instantiation_keeps_accepted_verdict` found it rejected R-Store @10 while its generic original was accepted) Value 5.
//~ OUTCOME value 5
enum OptMut: forget { Has(&mut Int), No }
fn put(p: &mut Int, q: &Int) -> Unit { *p = *q }
fn f(v: &mut OptMut) -> Int {
    match &mut *v {
        Has(r) => {
            let y = 5;
            put(&mut **r, &y);
            0
        },
        No => 0,
    }
}
fn main() -> Int {
    let x = 1;
    let o = Has(&mut x);
    f(&mut o);
    x
}
