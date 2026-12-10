// corpus.md §5.S.2 R-loan-handle-field-borrow-rc ❌ W-Type: `y = &(*q).r` borrows the field of an `Rc`'s payload holding `&mut n`, `*(*q).r = 5` writes through it, then `**y` reads `n` (hole, decision 7210; the MonitorHandles stream's `rc-field-borrow.w`)
// Storage past a handle lends no loan (R-Loan clause 17: every copy of the handle may write it), so `y` held nothing a write could end; decision 7210 made it reborrow the place `handle_target` resolved a write to (`n`; `behind_loan`, `handle_reach`). W-Type now rejects the write itself (an `&mut` reached through a handle is read-only there, W-Type clause 15), the one report: that R-Loan route was deleted (decision 7770). Unchecked, frozen-referent fires at `**y` (decision 7107).
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S2 { r: &mut n });
    let y = &(*q).r;
    *(*q).r = 5;
    let x = **y;
    destroy q;
    x
}
