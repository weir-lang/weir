// corpus.md §5.K.17 R-loan-with-answers-what-a-given-capability-lends ❌ R-Loan: a `with` answers by its `raise` clause what a capability that the handler was given lends, and a write of that place ends it (R-Loan clause 3, decision 17061)
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Get { tail op get() -> &Int; }
handler O(r: &Int) for Get { tail get() { self.r } }
effect F { raise op f() -> !; }
handler I[up: Get] for F { raise f() { up.get() } }
fn main() -> Int { let x = 1; with o = O(&x) { let p = with i = I[o] { i.f() }; x = 9; *p } }
