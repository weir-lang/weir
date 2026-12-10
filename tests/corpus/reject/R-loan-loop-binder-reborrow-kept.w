// corpus.md §5.K.152 R-loan-loop-binder-reborrow-kept ❌ R-Loan: the former A-loan-loop-binder-reborrow-kept, a loop re-taking `&mut x` for a `match` while `r` holds a copy of the previous iteration's payload binder, written through on the `N` path (decision 7943)
// Accepted before decision 7943: `r = a` copied the binder's `&mut`, which took no loan, and a loop's earlier binder loans of one `match` are its scrutinee loan's own (decision 1310), so the next `&mut x` ended nothing `r` held. A copy of an `&mut` is the reborrow `&mut *a` now (R-Loan clause 14, design decision 86), as `r = &mut *a` written out always was (rejected here before too), and the next iteration's `&mut x` ends it, so `*r` on the `N` path is R-Loan (Rust refuses it too: NLL problem case 3). Unchecked, `x` is never `N`, so the run reads 3.
//~ ERROR R-Loan @14
//~ UNCHECKED outcome
enum E: forget { V(Int), N }
fn main() -> Int {
    let x = V(1);
    let z = 0;
    let r = &mut z;
    let i = 0;
    loop {
        if i < 2 {
            match &mut x { V(a) => { r = a; }, N => () };
            *r = *r +% 1;
            i = add_proved(i, 1);
        } else { break }
    };
    *r
}
