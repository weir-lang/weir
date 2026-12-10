// corpus.md §5.S.2 R-loan-received-handle-copy-shared-shared ❌ W-Type: an `&mut` copied out of the payload of an `Rc` a function receives behind two shared borrows, `& &Rc[heap] S2`, is written, then read through the parameter (hole 7312, found by the lent route matrix's rows `n-param-*-wq-use`)
// W-Type rejects the copy `q = (**x).r`, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. The copy held two shared own loans in turn, the entry loan of `*x` and the one `*x` holds of the handle `**x`; `target_of` peeled only the first, so the write landed on the handle's storage and the entry loan stayed live. Hole 7312 peeled every level (`peel_shared`), landing the write where `*(**x).r = 5` does, and R-Loan reported the read until decision 7770 deleted that route. Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f(x: & &Rc[heap] S2) -> Int {
    let q = (**x).r;
    *q = 5;
    *(**x).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = f(&rb);
    destroy b;
    v
}
