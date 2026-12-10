// corpus.md §5.S.2 R-loan-handle-field-borrow-rc-glue ❌ W-Type: R-loan-handle-field-borrow-rc's write made by drop glue whose struct borrows the handle (decision 7210)
// W-Type rejects the glue's write through the `&mut n` `q`'s payload holds (W-Type clause 15), the one report: R-Loan's at destroying `g`, which ended `y`'s loan of `n` (`behind_loan`), went with decision 7770. Unchecked, frozen-referent fires at `**y`.
//~ ERROR W-Type @6
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct G: destruct { h: &Rc[heap] S2 } drop { *(**self.h).r = 5 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S2 { r: &mut n });
    let y = &(*q).r;
    let g = G { h: &q };
    destroy g;
    let x = **y;
    destroy q;
    x
}
