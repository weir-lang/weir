// corpus.md §5.S.2 R-loan-received-handle-copy-dyn ❌ W-Type: a `dyn` literal copies the `&mut` its `&Rc[heap] S2` parameter's payload holds and writes through the copy, then reads through the parameter (hole 7299)
// W-Type rejects the copy `q = (*x).r`, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the read: a `dyn` literal received its parameter through the entry kernel too, and the copy's write ended the entry loan as the place-spelled write did. Unchecked, frozen-referent reports the read. spikes/r7100-loan/handle-copy/ row rc-dyn-copy-w-after.
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let d = dyn[al] |x: &Rc[heap] S2| -> Int {
        let q = (*x).r;
        *q = 5;
        *(*x).r
    };
    let v = d(&b);
    destroy[al] d;
    destroy b;
    v
}
