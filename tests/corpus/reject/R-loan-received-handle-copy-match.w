// corpus.md §5.S.2 R-loan-received-handle-copy-match ❌ W-Type: an `&mut` read out of the payload of an `Rc` held in a received `Rc`'s payload is bound by a `match` and written, then read through the parameter (hole 7299)
// Two handles deep, W-Type rejects the copy of the inner payload's `&mut` into `Some`, an `&mut` copied out of storage reached past a handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the read: the binder's write landed where the place-spelled write does and ended the entry loan of `*x`. Unchecked, frozen-referent reports the read. spikes/r7100-loan/handle-copy/ row deep-fn-match-w-after.
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct S3: destruct { c: Rc[heap] S2 }
fn f(x: &Rc[heap] S3) -> Int {
    match Some<&mut Int>((*(*x).c).r) { Some(q) => { *q = 5; }, None => () };
    *(*(*x).c).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S3 { c: rc[al](S2 { r: &mut n }) });
    let v = f(&b);
    destroy b;
    v
}
