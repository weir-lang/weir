// corpus.md §5.S.2 R-loan-assign-borrows-overwritten-call ❌ R-Loan: `s = mk(&s.a)` after a self-loan: the call's result holds the loan of `s.a` the store into `s` ends (decision 10791)
// The result carries the argument's loan (R-Escape clause 2), pending across the write to `s`, which ends it (R-Loan clause 15); `*s.b` then uses what holds an ended loan. Rust refuses it (E0506). Unchecked, frozen-referent reports `*s.b`.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct S: forget { a: Int, b: &Int }
fn mk(r: &Int) -> S { S { a: 1, b: r } }
fn main() -> Int {
    let x = 0;
    let s = S { a: 41, b: &x };
    s.b = &s.a;
    s = mk(&s.a);
    *s.b
}
