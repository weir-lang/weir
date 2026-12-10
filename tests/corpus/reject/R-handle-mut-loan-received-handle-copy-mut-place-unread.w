// corpus.md §5.S.2 R-handle-mut-loan-received-handle-copy-mut-place-unread ❌ W-Type: `let m = &mut q; **m = 5` through the copy `q` of a received handle's payload `&mut`, nothing read through `x` after; `main` reads the target (decision 7681), which nothing observes: rejected all the same
// Walked7680's A-loan-received-handle-copy-mut-place-unread (value 5, decision 7681), imported under decision 7711: copying an `&mut` out of storage reached past a handle is rejected (K1); a reader reborrows it `&*`, whether or not anything uses the target afterwards. R-Loan's report of the write ending the entry loan `&*x` went with entry loans (decision 7770).
//~ ERROR W-Type @6
struct S2: forget { r: &mut Int }
fn f(x: &Rc[heap] S2) -> Int {
    let q = (*x).r;
    let m = &mut q;
    **m = 5;
    0
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    let w = *(*b).r;
    destroy b;
    v +% w
}
