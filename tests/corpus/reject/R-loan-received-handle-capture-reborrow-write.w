// corpus.md §5.S.2 R-loan-received-handle-capture-reborrow-write ❌ W-Type, R-Spawn: in a closure, a shared reborrow `&*q` of a captured copy of the `&mut` an `&Rc[heap] S2` parameter's payload holds, read after a write spelled through the handle (found by mutation: `handle_reach`'s filter, decision 7335)
// W-Type rejects the copy `q = (*x).r`, an `&mut` copied out of storage reached past the handle, and the write `*(*x).r = 6` through the handle's `&mut`, read-only there (W-Type clause 15). Until decision 7770 deleted the routes, R-Loan also reported @12 and @14: the write landed where the payload's `&mut` points (`handle_reach`, whose filter skipped the entry loan `&*x`; without it the read passed), ending `rr`'s loan, and calling `k` wrote what the entry loan `k` held froze (decision 7330). Unchecked, frozen-referent reports `*rr`. spikes/r7100-loan/handle-copy/ row rc-fn-capture-reb-none.
//~ ERROR W-Type @9
//~ ERROR W-Type @12
//~ ERROR R-Spawn @21
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f(x: &Rc[heap] S2) -> Int {
    let q = (*x).r;
    let k = || -> Unit {
        let rr = &*q;
        *(*x).r = 6;
        let t2 = *rr;
    };
    k();
    0
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    destroy b;
    v
}
