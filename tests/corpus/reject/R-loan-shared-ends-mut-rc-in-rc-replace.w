// corpus.md §5.S.4 R-loan-shared-ends-mut-rc-in-rc-replace ❌ W-Type: `replace((*(*w).c).r, 5)` through `w = &b` of an `Rc` in an `Rc`, then read through `w`: W-Type rejects the operand, a copy of the `&mut n` held past two handles (W-Type clause 15), and `w` is used after (hole H4, decision 7193; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p34-rc-in-rc-w-replace. Until decision 7770 deleted the route, R-Loan also reported the read, the call's write ending `w = &b`'s shared loan (R-Loan clause 15). A-loan-shared-reborrow-rc-in-rc-replace is the neighbour: the shared borrow a reborrow through the `&mut`, read before the write.
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct S3: destruct { c: Rc[heap] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S3 { c: rc[al](S2 { r: &mut n }) });
    let w = &b;
    replace((*(*w).c).r, 5);
    let x = *(*(*w).c).r;
    destroy b;
    x
}
