// corpus.md §5.S.4 R-loan-handle-field-borrow-rc-in-rc ❌ W-Type: R-loan-shared-ends-mut-rc-in-rc through `w = &(*b).c`, a shared borrow of the inner `Rc` an outer `Rc`'s payload holds, read through after `*(*(*b).c).r = 5` (hole, decision 7210; was A-loan-shared-past-handle-rc-in-rc, decision 7200, accepted until the MonitorHandles stream's monitor saw it)
// `w` borrows storage past a handle, which lends no loan (R-Loan clause 17). W-Type rejects the write through the `&mut n` held past the inner handle (W-Type clause 15), the one report: R-Loan's at the read, where `w` reborrowed `n` (`behind_loan`, as `handle_target` resolved the write handle by handle), went with decision 7770. Unchecked, `w`'s walk leaves the outer payload through the inner `Rc` and the `&mut` made outside a handle into the zone of `w`'s own stamp (decision 7107): frozen-referent fires at `*(**w).r`.
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct S3: destruct { c: Rc[heap] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S3 { c: rc[al](S2 { r: &mut n }) });
    let w = &(*b).c;
    *(*(*b).c).r = 5;
    let x = *(**w).r;
    destroy b;
    x
}
