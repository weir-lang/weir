// corpus.md §5.S.2 R-loan-handle-field-borrow-rc-whole ❌ W-Type: R-loan-handle-field-borrow-rc through a borrow of the payload whole, `w = &*q`, read as `*(*w).r` (decision 7210)
// W-Type rejects the write through the payload's `&mut n` (W-Type clause 15), the one report: R-Loan's at the read, where `w = &*q` reborrowed `n` (`behind_loan`), went with decision 7770. Unchecked, frozen-referent fires at `*(*w).r`.
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S2 { r: &mut n });
    let w = &*q;
    *(*q).r = 5;
    let x = *(*w).r;
    destroy q;
    x
}
