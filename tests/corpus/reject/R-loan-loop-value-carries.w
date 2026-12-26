// corpus.md §5.S.2 R-loan-loop-value-carries ❌ R-Loan: the value a `break` leaves a `loop` with carries the loans it has
//~ ERROR R-Loan @6
//~ ERROR R-Loan @7
//~ UNCHECKED violation frozen-referent
struct S: forget { p: &Int }
fn plain() -> Int { let x = 1; let y = loop { break &x }; x = 9; *y }
fn held() -> Int { let x = 1; let y = loop { if x == 1 { break S { p: &x } } else { () } }; x = 9; *y.p }
fn main() -> Int { plain() +% held() }
