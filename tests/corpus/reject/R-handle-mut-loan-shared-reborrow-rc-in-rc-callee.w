// corpus.md §5.S.4 R-handle-mut-loan-shared-reborrow-rc-in-rc-callee ❌ W-Type, R-Spawn: R-loan-shared-ends-mut-rc-in-rc-callee's former neighbour, the shared borrow a reborrow through the `&mut`, read before the write (decision 7200), which nothing observes: rejected all the same
// Formerly A-loan-shared-reborrow-rc-in-rc-callee, value 0, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @7
//~ ERROR R-Spawn @11
struct S2: forget { r: &mut Int }
struct S3: destruct { c: Rc[heap] S2 }
fn peek(h: &Rc[heap] S3) -> Int { let t = *(*(*h).c).r; *(*(*h).c).r = 5; t }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S3 { c: rc[al](S2 { r: &mut n }) });
    let x = peek(&b);
    destroy b;
    x
}
