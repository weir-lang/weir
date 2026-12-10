// corpus.md §5.K.54 R-loan-excl-reflect-field-write ❌ R-Loan: `&p.[f]` lends `p` whole, so writing `p` ends the loan its holder reads
// (kills `src/check/loans.rs:398:13: delete match arm ExprKind::ReflectField(b, _) in Checker<'_>::loan_place`) a reflected field's place is the whole value for loans.
//~ ERROR R-Loan @10
struct Point: forget copy { x: Int, y: Int }
fn main() -> Int {
    let p = Point { x: 1, y: 2 };
    comptime for f in fields<Point>() {
        let r = &p.[f];
        p = Point { x: 3, y: 4 };
        let s = r;
    };
    p.x
}
