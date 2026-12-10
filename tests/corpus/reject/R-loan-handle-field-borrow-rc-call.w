// corpus.md §5.S.2 R-loan-handle-field-borrow-rc-call ❌ W-Type: R-loan-handle-field-borrow-rc through a call result lending the borrow, `y = idr(&(*q).r)` (decision 7210)
// W-Type rejects the write through the payload's `&mut n` (W-Type clause 15), the one report. Before decision 7770 the result refined the operand's loan of `n` (`result_loan`, `behind_loan`), which the write ended, R-Loan at `**y`. Unchecked, frozen-referent fires at `**y`.
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn idr(r: &&mut Int) -> &&mut Int { r }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S2 { r: &mut n });
    let y = idr(&(*q).r);
    *(*q).r = 5;
    let x = **y;
    destroy q;
    x
}
