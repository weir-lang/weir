// corpus.md §5.S.2 A-escape-self-loan-repointed-move ✅ value 0: `s.b = &s.a; s.b = &x; let t = s; *t.b`: re-pointing the field away drops the self-loan, so the move moves no borrow of `s` (decision 10790)
// The second store replaces what `s` holds with `&x`'s origins, none a loan of `s` (R-Store clause 1, decision 9390), so `t` depends on `x` alone. Rust accepts it (the assignment kills the loan of `s.a`).
//~ OUTCOME value 0
struct S: forget { a: Int, b: &Int }
fn main() -> Int {
    let x = 0;
    let s = S { a: 41, b: &x };
    s.b = &s.a;
    s.b = &x;
    let t = s;
    *t.b
}
