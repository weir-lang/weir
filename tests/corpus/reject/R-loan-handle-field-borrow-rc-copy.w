// corpus.md §5.S.2 R-loan-handle-field-borrow-rc-copy ❌ W-Type: R-loan-handle-field-borrow-rc's write made through a clone of the handle, `q2 = rc_clone(&q)`, under `y = &(*q).r` (decision 7210)
// W-Type rejects `*(*q2).r = 5` (W-Type clause 15), the one report: R-Loan's at `**y`, where `handle_target` resolved the write to `n`, the place `y`'s loan lent (`behind_loan`), was deleted with it (decision 7770). Unchecked, frozen-referent fires at `**y`.
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S2 { r: &mut n });
    let y = &(*q).r;
    let q2 = rc_clone(&q);
    *(*q2).r = 5;
    destroy q2;
    let x = **y;
    destroy q;
    x
}
