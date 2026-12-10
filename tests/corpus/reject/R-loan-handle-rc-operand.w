// corpus.md §5.S.2 R-loan-handle-rc-operand ❌ R-Loan, W-Type: an `&mut n` read out of an `Rc`'s payload and handed to a callee that writes through it ends a shared loan of `n` live across the call (hole 6581)
// The operand `b.r` is a copy of the stored `&mut n` (`operand_target`, decision 6581): `set(b.r)` ends every loan of `n`, `w`'s among them.
//~ ERROR R-Loan @12
//~ ERROR W-Type @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn set(r: &mut Int) -> Unit { *r = 5 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let w = &n;
    set(b.r);
    let x = *w;
    destroy b;
    x
}
