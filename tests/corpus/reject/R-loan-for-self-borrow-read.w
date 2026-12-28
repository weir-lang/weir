// corpus.md §5.S.4 R-loan-for-self-borrow-read ❌ R-Loan clause 32: a loop stores a borrow through `s.w` into `s.p`, reads it and replaces it, `s` never handed on
// R-loan-for-self-borrow-call without the call: refused at the store all the same (decision 16910). Runs clean.
//~ ERROR R-Loan @8
//~ UNCHECKED outcome
struct Pt: forget copy { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Pt }
fn take(v: &mut S) -> Int { (*(*v).w).x = 5; *(*v).p }
fn main() -> Int { let o = Pt { x: 41, y: 0 }; let z = 0; let s = S { p: &z, w: &mut o }; let t = 0; for i in 0..2 { s.p = &(*s.w).x; t = *s.p; s.p = &z }; t }
