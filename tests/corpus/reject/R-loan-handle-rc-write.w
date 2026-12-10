// corpus.md §5.S.2 R-loan-handle-rc-write ❌ R-Loan, W-Type: a write through an `&mut n` stored in an `Rc`'s payload ends a shared loan of `n` live across it (hole 6581)
// `b`'s payload holds `&mut n`, so `*b.r = 5` writes `n`: the place past the handle resolves by the origins of `b` to `n` (R-Loan, decision 6581), which ends `w`'s loan `&n`, and the read `*w` after it is R-Loan. Before decision 6581 a place past a handle ended no loan, and unchecked the read sees 5 under a borrow taken at 0 (frozen-referent).
//~ ERROR R-Loan @11
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let w = &n;
    *b.r = 5;
    let x = *w;
    destroy b;
    x
}
