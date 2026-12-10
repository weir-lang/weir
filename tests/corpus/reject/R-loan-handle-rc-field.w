// corpus.md §5.S.2 R-loan-handle-rc-field ❌ R-Loan, W-Type: a write to a field of the struct an `&mut` stored in an `Rc` points to ends a shared loan of that field (hole 6581)
// `(*b.r).x = 5` writes `n.x` through the stored `&mut n` (decision 6581), ending `w`'s loan `&n.x`.
//~ ERROR R-Loan @12
//~ ERROR W-Type @12
//~ UNCHECKED violation frozen-referent
struct P: forget { x: Int, y: Int }
struct S2: forget { r: &mut P }
fn main[al: Alloc]() -> Int {
    let n = P { x: 1, y: 2 };
    let b = rc[al](S2 { r: &mut n });
    let w = &n.x;
    (*b.r).x = 5;
    let x = *w;
    destroy b;
    x
}
