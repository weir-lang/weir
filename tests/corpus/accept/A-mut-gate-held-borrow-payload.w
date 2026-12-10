// corpus.md §5.K.196 A-mut-gate-held-borrow-payload ✅ R-Store: a call handed `&mut **r`, `r` the payload of an `&mut Opt<&mut Int>` parameter, and a borrow of a block local stores nothing the local outlives: the storage behind the payload is typed by the borrow it stands behind, an `Int`, which holds no borrow (decision 644)
// (kills `src/check/driver.rs:1715:20: delete ! in Checker<'p>::held_borrow`, as of b3dd1345, under which that storage was typed `Opt<&mut Int>` and the call was R-Store @8) Value 5.
//~ OUTCOME value 5
enum Opt<T>: forget { Has(T), No }
fn put(p: &mut Int, q: &Int) -> Unit { *p = *q }
fn f(v: &mut Opt<&mut Int>) -> Int {
    match &mut *v {
        Has(r) => { let y = 5; put(&mut **r, &y); 0 },
        No => 0,
    }
}
fn main() -> Int {
    let x = 1;
    let o = Has<&mut Int>(&mut x);
    f(&mut o);
    x
}
