// corpus.md §5.S.2 R-handle-mut-frozen-handle-held-free-mut-written ❌ W-Type: an `Rc`'s payload holds an `&mut` made past another `Rc`'s handle; a shared borrow of the holder reads through it after the other `Rc`'s contents are written, which nothing observes: rejected all the same
// Formerly A-frozen-handle-held-free-mut-written, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) no `&mut` is made into storage an `Rc` or `Ref` reaches (K2); that storage is written by assignment or a built-in, whether or not anything uses the target afterwards.
//~ ERROR W-Type @8
struct S: forget { a: Int }
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let b = rc[al](S { a: 1 });
    let c = rc[al](S2 { r: &mut (*b).a });
    let w = &c;
    (*b).a = 5;
    let x = *(*w).r;
    destroy c;
    destroy b;
    x
}
