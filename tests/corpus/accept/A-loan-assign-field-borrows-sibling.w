// corpus.md §5.S.2 A-loan-assign-field-borrows-sibling ✅ value 41: `s.i = I { b: &s.a }`: the stored value borrows a field beside the one written, which the write leaves alone (decision 10791)
// Held across the write, the value's loan of `s.a` lies at no path of `s.i`, so the write ends nothing it holds (R-Loan clause 15). Rust accepts it.
//~ OUTCOME value 41
struct I: forget { b: &Int }
struct S: forget { a: Int, i: I }
fn main() -> Int {
    let x = 0;
    let s = S { a: 41, i: I { b: &x } };
    s.i = I { b: &s.a };
    *s.i.b
}
