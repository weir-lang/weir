// corpus.md §5.S.2 R-handle-mut-loan-handle-rc-closure-by-value-param ❌ W-Type: a closure taking an `Rc` by value, whose payload holds `&mut n`, writes through it and reads it again (mutation triage of decision 6724: survivor calls.rs:2071 `check_closure`), which nothing observes: rejected all the same
// Formerly A-loan-handle-rc-closure-by-value-param, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @8
struct S2: forget { r: &mut Int }
fn main[al: Alloc, f: Free]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let k = |h: Rc[heap] S2| -> Int { *h.r = 5; let x = *h.r; destroy[f] h; x };
    let y = k(rc_clone(&b));
    destroy[f] b;
    y
}
