// corpus.md §5.S.2 R-frozen-state-own-field-written-before-borrow ❌ R-Loan: R-frozen-state-own-field-written-in-clause with a write before the borrow: `self.x = 2; let p = &self.x; self.x = 5; *p`
// R-frozen-state-held-mut-written-before-borrow over the exclusive instance's own field (`Fresh::Own`, `Inst::stamps`): frozen-referent at `*p` (decision 7844).
//~ ERROR R-Loan @6
//~ UNCHECKED violation frozen-referent
effect E { tail op go() -> Int; }
handler S(mut x: Int) for E { tail go() { self.x = 2; let p = &self.x; self.x = 5; *p } }
fn main() -> Int { with s = S(1) { s.go() } }
