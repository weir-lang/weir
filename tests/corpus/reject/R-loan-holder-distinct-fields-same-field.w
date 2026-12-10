// corpus.md §5.S.4 R-loan-holder-distinct-fields-same-field ❌ R-Loan: one holder `S { m: &mut p.x, a: &p.x }` of an `&mut` and a shared borrow of the same field: the shared borrow ends the `&mut` (clause 14), so the write through `s.m` uses an ended loan (decision 7205; hole H2's witness, decision 7194)
// A-loan-holder-distinct-fields's neighbour. Unchecked, the write lands under `s.a` (frozen-referent).
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct P: forget { x: Int, y: Int }
struct S: forget { a: &Int, m: &mut Int }
fn main() -> Int {
    let p = P { x: 1, y: 2 };
    let s = S { m: &mut p.x, a: &p.x };
    *s.m = 5;
    *s.a
}
