// corpus.md §5.S.2 R-frozen-rc-reborrowed-mut-holder ❌ W-Type: an `&mut` reborrowed past an `Rc` through the `&mut n` its payload holds, stored in a struct a shared borrow then freezes; a write of `n` through the `Rc`, then a read through the borrow
// `b.r = &mut *(*q).r` was made past a handle, but its walk left the payload through the `&mut n` made outside one, so it is a loan of `n` with the run's stamp, not `FREE` (decision 7106). W-Type rejects the reborrow and the write `*(*q).r = 5` (an `&mut` reached through a handle is read-only there, W-Type clause 15); R-Loan's report at the read, the write ending `b`'s loan, was deleted with its route past the handle (decision 7770). Unchecked, `*(*w).r` resumes `w`'s zone at `b.r` and meets `n` written.
//~ ERROR W-Type @10
//~ ERROR W-Type @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S2 { r: &mut n });
    let b = S2 { r: &mut *(*q).r };
    let w = &b;
    *(*q).r = 5;
    let x = *(*w).r;
    destroy q;
    x
}
