// corpus.md §5.S.2 R-handle-mut-loan-received-handle-child-made-inside ❌ W-Type, R-Spawn: R-loan-received-handle-child-write's former neighbour, the write goes through an `Rc` `f` makes, not through `h` (decision 7250), which nothing observes: rejected all the same
// Formerly A-loan-received-handle-child-made-inside, value 0, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards. The child that wrote it before was incidental: `f` writes it itself.
//~ ERROR W-Type @9
//~ ERROR R-Spawn @16
struct S2: forget { r: &mut Int }
fn f[al: Alloc](h: &Rc[_] S2) -> Int {
    let k = 0;
    let c = rc[al](S2 { r: &mut k });
    *c.r = 5;
    destroy c;
    *(*h).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let x = f[al](&b);
    destroy b;
    x
}
