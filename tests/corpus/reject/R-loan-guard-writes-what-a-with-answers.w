// corpus.md §5.K.17 R-loan-guard-writes-what-a-with-answers ❌ R-Loan: the `raise` clause of a `with` answers what a field borrows, and the guard that its abort runs writes that place (R-Loan clause 3, decision 17061)
//~ ERROR R-Loan @6
//~ UNCHECKED violation frozen-referent
effect F { raise op f() -> !; }
handler D(r: &Int) for F { raise f() { self.r } }
fn main() -> Int { let x = 1; let p = with i = D(&x) { { i.f() } on_abort { x = 9 } }; *p }
