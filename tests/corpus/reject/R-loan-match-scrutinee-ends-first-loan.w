// corpus.md §5.K.206 R-loan-match-scrutinee-ends-first-loan ❌ R-Loan: a by-borrow `match &mut x` ends the exclusive loan `r` holds of `x`, the unit's first loan, though its arm writes nothing
// The scrutinee's `&mut x` keeps only its own loan and its binders' (decision 1310), so `r`'s `&mut x`, taken first, ends there and `match &mut *r` is R-Loan (R-Loan clause 14). The arm only reads `*a`, so no write ends the loan instead (decision 10863; kills `Ctx::binder_loans -> vec![1]`, which keeps node 1, here `r`'s loan, as a binder's).
//~ ERROR R-Loan @9
enum E: forget { V(Int), N }
fn main() -> Int {
    let x = V(1);
    let r = &mut x;
    let k = match &mut x { V(a) => *a, N => 0 };
    match &mut *r { V(b) => { *b = k; }, N => () };
    k
}
