// corpus.md §5.S.4 A-loan-holder-distinct-fields ✅ value 7: one holder `S { m: &mut p.x, a: &p.y }` of an `&mut` and a shared borrow of distinct fields of `p`: a write through `s.m` lands where its exclusive loan lends, `p.x`, never on `p.y`, which only the shared loan lends (R-Loan clauses 14, 15; decision 7205)
// Precision row P1 of decision 7201, rejected at the round's merged tip (the write through a holder of several own loans landed on `p` at any path). Rust accepts it; R-loan-holder-distinct-fields-same-field and R-loan-holder-distinct-fields-whole are the neighbours.
//~ OUTCOME value 7
struct P: forget { x: Int, y: Int }
struct S: forget { a: &Int, m: &mut Int }
fn main() -> Int {
    let p = P { x: 1, y: 2 };
    let s = S { m: &mut p.x, a: &p.y };
    *s.m = 5;
    *s.a +% *s.m
}
