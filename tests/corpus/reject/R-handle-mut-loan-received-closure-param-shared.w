// corpus.md §5.S.2 R-handle-mut-loan-received-closure-param-shared ❌ W-Type, R-Spawn: R-loan-received-closure-param-exit's former neighbour with `x: & &Rc[heap] S2` and no read after (decision 7263), which nothing observes: rejected all the same
// Formerly A-loan-received-closure-param-shared, value 0, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR R-Spawn @11
//~ ERROR W-Type @11
struct S2: forget { r: &mut Int }
fn app(g: fn(& &Rc[heap] S2) -> Int, x: & &Rc[heap] S2) -> Int { g(x) }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = app(|x: & &Rc[heap] S2| -> Int { *(**x).r = 5; 0 }, &rb);
    destroy b;
    v
}
