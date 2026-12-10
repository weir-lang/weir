// corpus.md §5.S.2 R-handle-mut-loan-received-handle-copy-byval-unobserved ❌ W-Type: a function receiving by value a holder `SH { h: &Rc[heap] S2 }` writes through a copy of the `&mut` its handle's payload holds, and nothing reads through the holder after (decision 7299), which nothing observes: rejected all the same
// Formerly A-loan-received-handle-copy-byval-unobserved, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) copying an `&mut` out of storage reached past a handle is rejected (K1); a reader reborrows it `&*`, whether or not anything uses the target afterwards.
//~ ERROR W-Type @7
struct S2: forget { r: &mut Int }
struct SH: forget { h: &Rc[heap] S2 }
fn f(x: SH) -> Int {
    let q = (*x.h).r;
    *q = 5;
    0
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = f(SH { h: &b });
    destroy b;
    v +% n
}
