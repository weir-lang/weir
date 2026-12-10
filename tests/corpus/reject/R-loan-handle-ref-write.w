// corpus.md §5.S.2 R-loan-handle-ref-write ❌ R-Loan, W-Type: a write through an `&mut n` stored in an `alloc_ref` cell ends a shared loan of `n` live across it (hole 6581)
// As R-loan-handle-rc-write, the struct holding `&mut n` stored in an arena cell `q: Ref`: `*q.r = 5` ends `w`'s loan `&n` (decision 6581).
//~ ERROR R-Loan @12
//~ ERROR W-Type @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let a = arena[al]();
    let q = alloc_ref(a, S2 { r: &mut n });
    let w = &n;
    *q.r = 5;
    *w
}
