// corpus.md §5.S.4 R-loan-operand-through-holder-local ❌ R-Loan: R-loan-operand-through-holder with the borrow in a local, `y = &w.r.b` through a struct `w` holding `&p`, on which the operand itself depends, so the call is refused (decision 16730)
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct Pair: forget { a: Int, b: Int }
struct W: forget { r: &Pair, n: Int }
fn bump(y: &Int, x: &mut Int) -> Unit { *x = *y }
fn main() -> Int {
    let p = Pair { a: 1, b: 2 };
    let w = W { r: &p, n: 0 };
    let y = &w.r.b;
    bump(y, &mut p.a);
    w.r.a
}
