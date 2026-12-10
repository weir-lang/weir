// corpus.md §5.S.2 R-loan-received-handle-copy-write ❌ W-Type: an `&mut` copied out of the payload of an `Rc` a function receives as `&Rc[heap] S2` is written, then read through the parameter (hole 7299, finding 7293)
// W-Type rejects the copy `q = (*x).r`, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. The copy held the entry loan of `*x` it was read through (`read_origins`), so its write first landed on that frozen storage and ended nothing; hole 7299 landed it where `*(*x).r = 5` does (`target_of`, past the shared own loan), ending the loan once walked (`walked_loans`), and R-Loan reported the read until decision 7770 deleted that route. Unchecked, frozen-referent reports the read. Witness: spikes/r7100-loan/lent/findings/7293-param-handle-copy-write.w.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f(x: &Rc[heap] S2) -> Int {
    let q = (*x).r;
    *q = 5;
    *(*x).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    destroy b;
    v
}
