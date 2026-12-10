// corpus.md §5.S.2 R-loan-excl-falsefriend ❌ R-Loan `let r = &p.b; let m = &mut p; m.b = 5; *r`: the `&mut` of the whole ends the loan of the field (finding 12, local case)
// `&mut p` ends every loan of an overlapping place, `&p.b` among them, so the read through `r` is a use of an ended loan: a read through `&` never observes a later store (decision 644). Static only: the run reads 5.
//~ ERROR R-Loan @10
struct Pair: forget { a: Int, b: Int }
fn main() -> Int {
    let p = Pair { a: 1, b: 2 };
    let r = &p.b;
    let m = &mut p;
    m.b = 5;
    *r
}
