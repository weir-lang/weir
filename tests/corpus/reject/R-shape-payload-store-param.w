// corpus.md §5.T R-shape-payload-store-param ❌ R-Loan, R-ShapeStable
// A function cannot store a borrow into its parameter's enum payload through an `&mut` parameter, even after its own write ended it.
//~ ERROR R-Loan @7
//~ ERROR R-ShapeStable @7
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
fn f(o: &mut Opt, out: &mut &Int) -> Unit {
    match &*o {
        Full(p) => { *out = p; *o = Empty },
        Empty => (),
    }
}
fn main() -> Int {
    let e = Full(4);
    let d = 0;
    let r = &d;
    f(&mut e, &mut r);
    *r
}
