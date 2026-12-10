// corpus.md §5.S.4 R-loan-match-shared-of-copied-holder ❌ R-Loan: `match &e` of a `copy` enum `e` holding `A(&mut o)`, beside its copy `c`, whose reborrow `&mut *e` is taken through the `&mut` that `e` holds: the shared loan of the scrutinee lends what that `&mut` points to, so it ends `c`'s loan and the later `match c` uses an ended loan (decision 13872)
// A match scrutinee takes R-Loan clause 14's step as a borrow does. Rust refuses the copy of an `&mut` outright (E0382 on `e` after the move into `c`).
//~ ERROR R-Loan @11
struct Pt: forget copy { x: Int, y: Int }
enum O: forget copy { A(&mut Pt), B }
fn main() -> Int {
    let o = Pt { x: 41, y: 2 };
    let e = A(&mut o);
    let c = e;
    let v = match &e { A(s) => (**s).y, B => 0 };
    match c { A(r) => (*r).x = 5, B => () };
    v
}
