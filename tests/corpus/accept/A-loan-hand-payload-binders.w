// corpus.md §5.S.3 A-loan-hand-payload-binders ✅ R-Loan: the two payload binders of one `match &mut e` arm handed together, `bump(v, &*k)` (decision 1310; formerly R-Loan)
// A payload binder takes a loan of its payload, a field of the variant below the scrutinee's place: `k` and `v` lend disjoint places. Value 7.
//~ OUTCOME value 7
enum Slot: forget { Full(Int, Int), Empty }
fn bump(x: &mut Int, y: &Int) -> Unit { *x = *x +% *y; }
fn main() -> Int {
    let e = Full(3, 4);
    match &mut e { Full(k, v) => bump(v, &*k), Empty => () };
    match &e { Full(k, v) => *v, Empty => 0 }
}
