// corpus.md §5.S.2 R-loan-handle-field-borrow-rc-mutmut ❌ W-Type: R-loan-handle-field-borrow-rc with the payload holding `&mut m`, `m = &mut n`: `y = &(*q).r`, `**(*q).r = 5`, `***y` (decision 7210)
// W-Type rejects `**(*q).r = 5` (W-Type clause 15), the one report: R-Loan's at `***y`, where `y` reborrowed `m` (`handle_reach`) and the write through `m`'s `&mut` ended that loan, went with decision 7770. Unchecked, frozen-referent fires at `***y`.
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let m = &mut n;
    let q = rc[al](S2 { r: &mut m });
    let y = &(*q).r;
    **(*q).r = 5;
    let x = ***y;
    destroy q;
    x
}
