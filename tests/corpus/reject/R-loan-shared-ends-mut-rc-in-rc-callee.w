// corpus.md §5.S.4 R-loan-shared-ends-mut-rc-in-rc-callee ❌ W-Type, R-Spawn: `peek(&b)` writing `*(*(*h).c).r` and reading it back, an `Rc` in an `Rc`: W-Type rejects the write through the `&mut n` held past two handles, read-only there (W-Type clause 15), and `peek` reads through `h` after (hole H4, decision 7193; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p36-rc-in-rc-callee-inside. Until decision 7770 deleted the route, R-Loan also reported the read, the write ending `h`'s shared loan (R-Loan clause 15). A-loan-shared-reborrow-rc-in-rc-callee is the neighbour: the shared borrow a reborrow through the `&mut`, read before the write.
//~ ERROR W-Type @8
//~ ERROR R-Spawn @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct S3: destruct { c: Rc[heap] S2 }
fn peek(h: &Rc[heap] S3) -> Int { *(*(*h).c).r = 5; *(*(*h).c).r }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S3 { c: rc[al](S2 { r: &mut n }) });
    let x = peek(&b);
    destroy b;
    x
}
