// corpus.md §5.S.4 R-loan-match-mut-of-copied-holder ❌ R-Loan: R-loan-match-shared-of-copied-holder with `match &mut e`: the exclusive loan of the scrutinee lends what the `&mut` that `e` holds points to, so it ends the copy `c`'s reborrow `&mut *e` taken through it (decision 13872)
//~ ERROR R-Loan @10
struct Pt: forget copy { x: Int, y: Int }
enum O: forget copy { A(&mut Pt), B }
fn main() -> Int {
    let o = Pt { x: 41, y: 2 };
    let e = A(&mut o);
    let c = e;
    let v = match &mut e { A(s) => (**s).y, B => 0 };
    match c { A(r) => (*r).x = 5, B => () };
    v
}
