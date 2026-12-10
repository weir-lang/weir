// corpus.md §5.S.4 R-loan-shared-ends-mut-rc-in-rc ❌ W-Type: `w = &b` of an `Rc` whose payload holds an `Rc` holding `&mut n`, `*(*(*w).c).r = 5`, then read through `w`: W-Type rejects the write through the `&mut n` held past two handles, read-only there (W-Type clause 15), and `w` is used after (hole H4, decision 7193; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p25-rc-in-rc. Until decision 7770 deleted the route, R-Loan also reported the read, the write ending `w = &b`'s shared loan (R-Loan clause 15). R-loan-handle-field-borrow-rc-in-rc is the same through `w = &(*b).c`, storage past a handle, which reborrows what the inner payload's `&mut` points to (decision 7210).
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct S3: destruct { c: Rc[heap] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S3 { c: rc[al](S2 { r: &mut n }) });
    let w = &b;
    *(*(*w).c).r = 5;
    let x = *(*(*w).c).r;
    destroy b;
    x
}
