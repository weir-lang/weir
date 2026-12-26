// corpus.md §5.S.4 A-loan-for-self-borrow-read ✅ R-Loan: R-loan-for-self-borrow-call where each iteration reads the borrow and replaces it, and no call is handed `s`
// The neighbour of R-loan-for-self-borrow-call (decision 16572).
//~ OUTCOME value 41
struct Pt: forget copy { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Pt }
fn take(v: &mut S) -> Int { (*(*v).w).x = 5; *(*v).p }
fn main() -> Int { let o = Pt { x: 41, y: 0 }; let z = 0; let s = S { p: &z, w: &mut o }; let t = 0; for i in 0..2 { s.p = &(*s.w).x; t = *s.p; s.p = &z }; t }
