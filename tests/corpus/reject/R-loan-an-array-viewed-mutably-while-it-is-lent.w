// corpus.md §5.K.208 R-loan-an-array-viewed-mutably-while-it-is-lent ❌ R-Loan: `w` borrows `arr`, a `&mut` view of it is taken in the loop, and `w` is read after it
// Found by breaking the self-hosted check: with a mutant of `result` (handing.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Loan @9
//~ UNCHECKED outcome
fn main() -> i32 {
    let arr = [2i32];
    let w = &arr;
    loop { let v = array_view_mut(&mut arr); break; };
    array_get(w, 0)
}
