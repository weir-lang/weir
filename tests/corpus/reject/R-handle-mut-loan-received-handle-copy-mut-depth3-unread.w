// corpus.md §5.S.2 R-handle-mut-loan-received-handle-copy-mut-depth3-unread ❌ W-Type, R-Store: `w3(&mut m)`, `m = &mut q`, `q` a copy of a received handle's payload `&mut`, nothing read through `x` after; `main` reads the target (decision 7681), which nothing observes: rejected all the same
// Walked7680's A-loan-received-handle-copy-mut-depth3-unread (value 5, decision 7681), imported under decision 7711: copying an `&mut` out of storage reached past a handle is rejected (K1); a reader reborrows it `&*`, whether or not anything uses the target afterwards.
//~ ERROR W-Type @8
//~ ERROR R-Store @10
struct S2: forget { r: &mut Int }
fn w3(m: &mut &mut &mut Int) -> Unit { ***m = 5 }
fn f(x: &Rc[heap] S2) -> Int {
    let q = (*x).r;
    let m = &mut q;
    w3(&mut m);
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
