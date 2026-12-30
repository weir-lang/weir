// corpus.md §5.K.208 R-loan-lent-beside-the-field-of-a-replaced-record ❌ R-Loan, R-Store: `*s` is given a struct that holds `m`, and a call is handed `m` beside `s.p`
//~ ERROR R-Store @8
//~ ERROR R-Loan @9
//~ UNCHECKED outcome
struct S: forget { p: &Int, w: &mut Int }
fn both(x: &mut Int, y: &Int) -> Int { *y }
fn f(s: &mut S, m: &mut Int) -> Int {
    let y = 0; let r = &y; *s = S { p: r, w: m };
    both(m, s.p)
}
fn main() -> Int { 0 }
