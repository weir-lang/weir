// corpus.md §5.S.2 A-loan-assign-fresh-over-self-loan ✅ value 0: `s.b = &s.a; s = S { a: 1, b: &x }; *s.b`: a value borrowing none of `s` replaces the self-borrowing one (decision 10791)
// The write ends the loan of `s.a` the old value held, which nothing holds once `s` is replaced (R-Escape clause 4), so `*s.b` reads `x`. Rust accepts it.
//~ OUTCOME value 0
struct S: forget { a: Int, b: &Int }
fn main() -> Int {
    let x = 0;
    let s = S { a: 41, b: &x };
    s.b = &s.a;
    s = S { a: 1, b: &x };
    *s.b
}
