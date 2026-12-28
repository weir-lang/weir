// corpus.md §5.S.2 R-escape-self-reborrow-read-in-place ❌ R-Loan clause 32: `s.p = &(*s.w).x`, a borrow through `s.w`, which `s` holds beside it, read in place alone
// Runs clean here (value 42), and Rust accepts it: refused where it is stored, as no use of `s` whole could follow (decision 16910). `let p = &(*s.w).x` keeps the two apart.
//~ ERROR R-Loan @11
//~ UNCHECKED outcome
struct Pt: forget copy { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Pt }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    let s = S { p: &z, w: &mut o };
    s.p = &(*s.w).x;
    *s.p +% 1
}
