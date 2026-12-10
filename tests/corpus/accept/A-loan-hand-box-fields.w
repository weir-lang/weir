// corpus.md §5.S.3 A-loan-hand-box-fields ✅ R-Loan: disjoint fields of a box's contents handed together, `bump(&mut (*bx).a, &(*bx).b)` (decision 1310; formerly R-Loan)
// A box's contents are the path `*` below the box's storage, so `*.a` and `*.b` are apart. Value 3.
//~ OUTCOME value 3
struct Pair: forget { a: Int, b: Int }
fn bump(x: &mut Int, y: &Int) -> Unit { *x = *x +% *y; }
fn main[al: Alloc, fr: Free]() -> Int {
    let bx = new[al] Pair { a: 1, b: 2 };
    bump(&mut (*bx).a, &(*bx).b);
    let r = (*bx).a;
    destroy[fr] bx;
    r
}
