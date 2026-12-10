// corpus.md §5.S.4 R-loan-shared-ends-mut-ref-in-ref ❌ R-Loan, W-Type: `s = &n` beside the `&mut n` an arena `Ref` in a `Ref` holds, written through `w = &b`: `s = &n`, taken while `b`'s payload chain holds `&mut n`, ends that `&mut` (clause 14), so every later use of `b` uses an ended loan (hole H4, decision 7193; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p71-ref-in-ref-w. A-loan-shared-after-mut-ref-in-ref is the neighbour: the shared borrow taken after the `&mut`'s last use.
//~ ERROR R-Loan @14
//~ ERROR W-Type @15
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct S3: forget { c: Ref[home] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let a = arena[al]();
    let q = alloc_ref(a, S2 { r: &mut n });
    let b = alloc_ref(a, S3 { c: q });
    let s = &n;
    let w = &b;
    *(*w).c.r = 5;
    *s
}
