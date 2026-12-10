// corpus.md §5.S.3 A-loan-hand-disjoint-fields ✅ R-Loan: `bump(&mut p.a, &p.b)` hands an `&mut` beside a borrow of a disjoint field of one local (decision 1310; formerly R-Loan)
// *Handing* compares the places two borrows lend as *Exclusivity* compares loans: the paths `a` and `b` are apart, so the storage `p` both lie in is not where they meet. Value 3.
//~ OUTCOME value 3
struct Pair: forget { a: Int, b: Int }
fn bump(x: &mut Int, y: &Int) -> Unit { *x = *x +% *y; }
fn main() -> Int {
    let p = Pair { a: 1, b: 2 };
    bump(&mut p.a, &p.b);
    p.a
}
