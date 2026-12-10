// corpus.md §5.S.2 R-loan-assign-borrows-overwritten ❌ R-Loan: `s = S { a: 1, b: &s.a }` stores a value borrowing the old `s.a`, which the store overwrites, then reads `*s.b` (decision 10791)
// The write to `s` ends every loan of `s` (R-Loan clause 15), the one the stored value holds among them: pending across the write, the value holds it ended, so `*s.b` uses what holds an ended loan. Base took the value's origins before the write and found no holder of the temporary's loan, so `s` held it live. Rust refuses it (E0506). Unchecked, frozen-referent reports `*s.b`.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct S: forget { a: Int, b: &Int }
fn main() -> Int {
    let x = 0;
    let s = S { a: 41, b: &x };
    s = S { a: 1, b: &s.a };
    *s.b
}
