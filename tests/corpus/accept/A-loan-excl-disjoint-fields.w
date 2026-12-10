// corpus.md §5.S.2 A-loan-excl-disjoint-fields ✅ `&mut p.a` and `&mut p.b` live at once
// Loans of disjoint field paths of one local do not overlap, so neither `&mut` ends the other (decision 644). Value 30.
//~ OUTCOME value 30
struct Pair: forget { a: Int, b: Int }
fn main() -> Int {
    let p = Pair { a: 1, b: 2 };
    let x = &mut p.a;
    let y = &mut p.b;
    *x = 10;
    *y = 20;
    let r = &p.a;
    *r +% p.b
}
