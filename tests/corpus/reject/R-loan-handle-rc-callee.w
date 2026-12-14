// corpus.md §5.S.2 R-loan-handle-rc-callee ❌ R-Loan, W-Type, R-Spawn: a call given a shared borrow of an `Rc` whose payload holds `&mut n` writes `n`, ending a shared loan of `n` live across it (hole 6581)
// `&b`'s type reaches an `&mut` through the handle, so `poke(&b)` is a writer of what that `&mut` points to (`writer_ends_loans`, decision 6581): it ends `w`'s loan `&n` and the read `*w` after it is R-Loan.
//~ ERROR W-Type @8
//~ ERROR R-Loan @13
//~ ERROR R-Spawn @13
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn poke(b: &Rc[heap] S2) -> Unit { *b.r = 5 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let w = &n;
    poke(&b);
    let x = *w;
    destroy b;
    x
}
