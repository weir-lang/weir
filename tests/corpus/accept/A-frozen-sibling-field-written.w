// corpus.md §5.S.2 A-frozen-sibling-field-written ✅ value 6: a write of `s.b` while `w = &s.a` is live meets no loan of `s.a`, and the frozen-referent monitor sees a write of another slot (decision 6500)
// Distinct fields do not overlap (R-Loan clause 14), and the monitor compares the stamps of the slots `*w` passes (`s`'s cell, field `a`), never field `b`'s. The neighbour of R-loan-call-writes-behind-mut.
//~ OUTCOME value 6
struct P: forget { a: Int, b: Int }
fn main() -> Int {
    let s = P { a: 1, b: 2 };
    let w = &s.a;
    s.b = 5;
    *w +% s.b
}
