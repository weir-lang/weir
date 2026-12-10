// corpus.md §5.S.2 R-handle-mut-loan-handle-copy-reborrow-write-local ❌ R-Loan, W-Type: an `&mut` copied out of an `Rc` payload through a local shared borrow `x = &b` is reborrowed `&mut *q` and written through; `x` is not read after (precision regained, decision 7336), which nothing observes: rejected all the same
// Formerly A-loan-handle-copy-reborrow-write-local, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) copying an `&mut` out of storage reached past a handle is rejected (K1); a reader reborrows it `&*`, whether or not anything uses the target afterwards. R-Loan also reports the write through `m`, which ends `&b`'s loan.
//~ ERROR W-Type @10
//~ ERROR R-Loan @12
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let x = &b;
    let q = (*x).r;
    let m = &mut *q;
    *m = 5;
    destroy b;
    n
}
