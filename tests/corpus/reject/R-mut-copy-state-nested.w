// corpus.md §5.S.7 R-mut-copy-state-nested ❌ R-HandOut, R-Loan: a clause builds an inner instance on its own state field `self.h` and writes `*self.h` while `p` lives (hunt h19) (decision 7940)
// Reading `self.h` by value copies the state's `&mut`: the reborrow `&mut *self.h`.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
effect Q { tail op run() -> Int; }
handler HQ(mut h: &mut Int) for Q { tail run() { with a = HS(self.h) { let p = a.peek(); *self.h = 5; *p } } }
fn main() -> Int { let n = 1; with q = HQ(&mut n) { q.run() } }
