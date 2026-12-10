// corpus.md §5.S.2 R-handle-mut-loan-received-handle-copy-mut-let-bound-reader ❌ W-Type: R-loan-received-handle-copy-mut-let-bound with `rmm`, which only reads through `**m`; `f` reads through `x` after (hole 7680), which nothing observes: rejected all the same
// Walked7680's A-loan-received-handle-copy-mut-let-bound-reader (value 0), imported under decision 82 (decision 7711): copying an `&mut` out of storage reached past a handle is rejected (K1); a reader reborrows it `&*`, whether or not anything uses the target afterwards. Its reader rewrite, `q = &*(*x).r` with `m = &mut q` handed to `rmm(m: &mut &Int)`, is R-Loan (a callee handed `&mut` to a local borrow may store into it).
//~ ERROR W-Type @7
struct S2: forget { r: &mut Int }
fn rmm(m: &mut &mut Int) -> Int { **m }
fn f(x: &Rc[heap] S2) -> Int {
    let q = (*x).r;
    let m = &mut q;
    let t = rmm(m);
    *(*x).r +% t
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    destroy b;
    v
}
