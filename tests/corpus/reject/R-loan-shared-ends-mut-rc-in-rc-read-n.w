// corpus.md §5.S.4 R-loan-shared-ends-mut-rc-in-rc-read-n ❌ R-Loan, W-Type: `s = &n` beside the `&mut n` an `Rc` in an `Rc` holds, written through `w = &b`: `s = &n`, taken while `b`'s payload chain holds `&mut n`, ends that `&mut` (clause 14), so every later use of `b` uses an ended loan (hole H4, decision 7193; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p33-rc-in-rc-w-read-s. A-loan-shared-after-mut-rc-in-rc-read-n is the neighbour: the shared borrow taken after the `&mut`'s last use.
//~ ERROR R-Loan @12
//~ ERROR W-Type @13
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct S3: destruct { c: Rc[heap] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S3 { c: rc[al](S2 { r: &mut n }) });
    let s = &n;
    let w = &b;
    *(*(*w).c).r = 5;
    let x = *s;
    destroy b;
    x
}
