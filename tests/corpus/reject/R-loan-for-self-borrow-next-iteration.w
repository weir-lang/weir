// corpus.md §5.S.4 R-loan-for-self-borrow-next-iteration ❌ R-Loan: R-loan-for-self-borrow-call with the call before the store, which the next iteration's call meets
// The loop's head joined what `s` depends on, itself among it, and not where a store made it so, which is what a call reads to end that loan too (R-Loan clause 15, decision 16572).
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
struct Pt: forget copy { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Pt }
fn take(v: &mut S) -> Int { (*(*v).w).x = 5; *(*v).p }
fn main() -> Int { let o = Pt { x: 41, y: 0 }; let z = 0; let s = S { p: &z, w: &mut o }; let t = 0; 
    for i in 0..2 { t = take(&mut s); s.p = &(*s.w).x }; t }
