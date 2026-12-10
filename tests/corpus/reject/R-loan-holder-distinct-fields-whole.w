// corpus.md §5.S.4 R-loan-holder-distinct-fields-whole ❌ R-Loan: one holder of `&mut p.x` and a shared borrow of `p` whole: `p` covers `p.x`, so the shared borrow ends the `&mut` (R-Loan clause 14; decision 7205)
// A-loan-holder-distinct-fields's neighbour. Unchecked, the write lands under `s.a` (frozen-referent).
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct P: forget { x: Int, y: Int }
struct S: forget { a: &P, m: &mut Int }
fn main() -> Int {
    let p = P { x: 1, y: 2 };
    let s = S { m: &mut p.x, a: &p };
    *s.m = 5;
    (*s.a).x
}
