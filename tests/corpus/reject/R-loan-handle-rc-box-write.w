// corpus.md §5.S.2 R-loan-handle-rc-box-write ❌ R-Loan: `w = &n`, taken while the `Rc`'s payload holds `&mut n`, ends that `&mut`, so the write into the box beside it, through `h`, uses an ended loan (decisions 6721, 6722, 7184)
// Until decision 7184 the write `(*h.bx).x = 5`, which lands on the box and not on `n`, ended no loan and the program was accepted. R-Loan clause 14 now holds both ways. A-loan-handle-rc-box-write keeps 6721's point through the reborrow `w = &*h.r`.
//~ ERROR R-Loan @10
struct P: forget { x: Int }
struct SB: destruct { r: &mut Int, bx: Box[home] P }
fn main[al: Alloc, fr: Free]() -> Int {
    let n = 1;
    let h = rc[al](SB { r: &mut n, bx: new[al] P { x: 2 } });
    let w = &n;
    (*h.bx).x = 5;
    let x = *w +% (*h.bx).x;
    destroy[fr] h;
    x
}
