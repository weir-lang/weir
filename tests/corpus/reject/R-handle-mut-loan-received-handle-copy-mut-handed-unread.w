// corpus.md §5.S.2 R-handle-mut-loan-received-handle-copy-mut-handed-unread ❌ W-Type: R-loan-received-handle-copy-mut-handed with no read through `x` after the call (hole 7378), which nothing observes: rejected all the same
// Formerly A-loan-received-handle-copy-mut-handed-unread, value 0, accepted by R-Loan's precision. Under decision 82 (decision 7711) copying an `&mut` out of storage reached past a handle is rejected (K1); a reader reborrows it `&*`, whether or not anything uses the target afterwards.
//~ ERROR W-Type @7
struct S2: forget { r: &mut Int }
fn wmm(m: &mut &mut Int) -> Unit { **m = 5 }
fn f<r: region>[pn: Panic](x: &Gen[r] S2) -> Int {
    let q = (*[pn] *x).r;
    wmm(&mut q);
    0
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let n = 0;
    let pl = pool[al]();
    let b = gen_new(pl, S2 { r: &mut n });
    let v = f[pn](&b);
    destroy pl;
    v
}
