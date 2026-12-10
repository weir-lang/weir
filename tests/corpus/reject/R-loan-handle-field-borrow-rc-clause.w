// corpus.md §5.S.2 R-loan-handle-field-borrow-rc-clause ❌ W-Type: R-loan-handle-field-borrow-rc's write made by a clause of an instance whose state borrows the handle (decision 7210)
// W-Type rejects the clause's write through the `&mut n` `q`'s payload holds (W-Type clause 15), the one report: R-Loan's at entering `c`, which ended `y`'s loan of `n` (`behind_loan`), went with decision 7770. Unchecked, frozen-referent fires at `**y`.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect Pw { tail op poke() -> Unit; }
handler HW(mut h: &Rc[heap] S2) for Pw { tail poke() { *(**self.h).r = 5 } }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S2 { r: &mut n });
    let y = &(*q).r;
    with c = HW(&q) { c.poke() };
    let x = **y;
    destroy q;
    x
}
