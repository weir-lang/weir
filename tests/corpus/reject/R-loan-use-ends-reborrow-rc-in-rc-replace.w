// corpus.md §5.S.4 R-loan-use-ends-reborrow-rc-in-rc-replace ❌ W-Type: `s = &*(*(*b).c).r`, a reborrow through the `&mut n` an `Rc` in an `Rc` holds, is held across `replace((*(*w).c).r, 5)` through `w = &b`, whose operand copies the `&mut n` out past the handles (W-Type clause 15), and `s` is read after (hole H4's reborrow form; decisions 7180, 7193, 7200)
// Accepted at `bd8dc47bf` with value 5; no monitor sees it: the run's frozen-referent does not fire on a reborrow taken through an `&mut` an `Rc` payload holds (decision 7200 records the gap), so the case has no UNCHECKED line. A-loan-reborrow-read-before-rc-in-rc-replace is the neighbour. R-Loan's read of `s`, the reborrow ended by the use of `(*(*w).c).r`, was lost with decision 7770.
//~ ERROR W-Type @11
struct S2: forget { r: &mut Int }
struct S3: destruct { c: Rc[heap] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S3 { c: rc[al](S2 { r: &mut n }) });
    let s = &*(*(*b).c).r;
    let w = &b;
    replace((*(*w).c).r, 5);
    let x = *s;
    destroy b;
    x
}
