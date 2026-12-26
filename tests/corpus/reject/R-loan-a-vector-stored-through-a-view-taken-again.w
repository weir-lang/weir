// corpus.md §5.K.208 R-loan-a-vector-stored-through-a-view-taken-again ❌ R-Loan: a second `&mut` view of `arr` is taken in the loop, and the store goes through the first
// Found by breaking the self-hosted check: with a mutant of `forgets` (prove.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Loan @9
//~ UNCHECKED outcome
fn main() -> i32 {
    let arr = [1i32, 0];
    let v = array_view_mut(&mut arr);
    loop { let w = array_view_mut(&mut arr); break; };
    simd_store(v, 0usize, simd_splat<Simd[2] i32>(0));
    0
}
