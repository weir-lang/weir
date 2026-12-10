// corpus.md §5.S.2 R-frozen-state-held-mut-written-before-borrow ❌ R-Loan: R-frozen-state-own-field-written-in-clause through the state's `&mut`, with a write before the borrow: `*self.r = 2; let p = &*self.r; *self.r = 5; *p`
// A borrow made in a clause after a write in it is still fresh: no clause entered since it was taken, whatever the run's write stamp did after the entry (`M::through`'s `entered[i] > a.epoch`). Frozen-referent at `*p`; under the mutant `> -> <` it was stale and the run ended `value 5` (decision 7844).
//~ ERROR R-Loan @6
//~ UNCHECKED violation frozen-referent
effect E { tail op go() -> Int; }
handler S(mut r: &mut Int) for E { tail go() { *self.r = 2; let p = &*self.r; *self.r = 5; *p } }
fn main() -> Int { let x = 1; with s = S(&mut x) { s.go() } }
