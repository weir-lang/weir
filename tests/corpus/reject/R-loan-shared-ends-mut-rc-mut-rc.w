// corpus.md §5.S.4 R-loan-shared-ends-mut-rc-mut-rc ❌ W-Type: `Rc` → `&mut Rc` → `&mut n`: a write through `w = &b` read back through `w`: W-Type rejects the write through the `&mut n` held past two handles, read-only there (W-Type clause 15), and `w` is used after (hole H4, decision 7193; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p54-rc-mut-rc-chain. Until decision 7770 deleted the route, R-Loan also reported the read, the write ending `w = &b`'s shared loan (R-Loan clause 15). A-loan-shared-reborrow-rc-mut-rc is the neighbour: the shared borrow a reborrow through the `&mut`, read before the write.
//~ ERROR W-Type @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct S4: forget { m: &mut Rc[heap] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let inner = rc[al](S2 { r: &mut n });
    let b = rc[al](S4 { m: &mut inner });
    let w = &b;
    *(*(*w).m).r = 5;
    let x = *(*(*w).m).r;
    destroy b;
    destroy inner;
    x
}
