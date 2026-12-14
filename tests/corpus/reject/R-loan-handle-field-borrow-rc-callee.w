// corpus.md §5.S.2 R-loan-handle-field-borrow-rc-callee ❌ W-Type, R-Spawn: R-loan-handle-field-borrow-rc's write made by a callee handed `&q` (decision 7210)
// W-Type rejects the callee's write through the `&mut n` the payload holds (W-Type clause 15), the one report: R-Loan's at handing `&q`, which ended `y`'s loan of `n` (`behind_loan`), went with decision 7770. Unchecked, frozen-referent fires at `**y`.
//~ ERROR W-Type @7
//~ ERROR R-Spawn @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn poke(b: &Rc[heap] S2) -> Unit { *(**b).r = 5 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S2 { r: &mut n });
    let y = &(*q).r;
    poke(&q);
    let x = **y;
    destroy q;
    x
}
