// corpus.md §5.S.2 R-loan-received-handle-copy-capture ❌ W-Type: an `&mut` copied out of a received `Rc`'s payload is captured by a closure called by name that writes through it, then read through the parameter (hole 7299)
// W-Type rejects the copy `q = (*x).r`, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the call of `k`: the closure's write landed on the captured stand-in (`note_landed`, `ClosureSig::writes`; inside the closure walked past, `walked_loans`), so the call ended the entry loan of `*x` the copy and the closure held. Unchecked, frozen-referent reports the read. spikes/r7100-loan/handle-copy/ row rc-fn-capture-w-after.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f(x: &Rc[heap] S2) -> Int {
    let q = (*x).r;
    let k = || -> Unit { *q = 5; };
    k();
    *(*x).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    destroy b;
    v
}
