// corpus.md §5.S.2 R-loan-assign-borrows-overwritten-via-local ❌ R-Loan: `let t = S { a: 1, b: &s.a }; s = t; *s.b`: the stored value's loan of `s.a` is ended by the store it rides in (decision 10791)
// `t` holds the loan and the write ends it there (R-Loan clause 15), but base stored the origins `t` had before the write, the live loan among them, into `s`. Now the value is held across the write and stores the ended loan. Rust refuses it (E0506). Unchecked, frozen-referent reports `*s.b`.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S: forget { a: Int, b: &Int }
fn main() -> Int {
    let x = 0;
    let s = S { a: 41, b: &x };
    let t = S { a: 1, b: &s.a };
    s = t;
    *s.b
}
