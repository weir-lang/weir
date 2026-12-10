// corpus.md §5.S.2 R-loan-handle-field-borrow-ref ❌ W-Type: R-loan-handle-field-borrow-rc through an `alloc_ref` cell: `y = &q.r`, `*q.r = 5`, `**y` (hole, decision 7210; the MonitorHandles stream's `ref-field-borrow.w`)
// As R-loan-handle-field-borrow-rc: W-Type rejects the write through the cell's `&mut n` (W-Type clause 15), the one report; R-Loan's at `**y` (`y`'s shared loan of `n`, `handle_reach`) went with decision 7770. Unchecked, frozen-referent fires at `**y` (decision 7107).
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let a = arena[al]();
    let q = alloc_ref(a, S2 { r: &mut n });
    let y = &q.r;
    *q.r = 5;
    **y
}
