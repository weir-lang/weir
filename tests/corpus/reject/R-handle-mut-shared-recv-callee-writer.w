// corpus.md §5.S.2 R-handle-mut-shared-recv-callee-writer ❌ W-Type, R-Loan, R-SharedState: in a `shared` receiver's clause, `s = &*self.m` is live while `w2(&mut self.m)` hands a writer an `&mut` to the state's `&mut`; `*s` read after (hunt b08)
// `&mut p` of a `shared` receiver's state whose type reaches an `&mut` is W-Type (decision 82, K1′; decision 7713): the syntactic reading lost the crossing when the `&mut &mut` was made, `&mut self.m` dereferencing no `&mut`. Unchecked, frozen-referent reports the read. The exclusive receiver's twin is Behind7690's. Neighbour: A-handle-mut-excl-recv-writes-state.
//~ ERROR R-Loan @9
//~ ERROR R-SharedState @9
//~ ERROR W-Type @9
//~ UNCHECKED violation frozen-referent
fn w2(p: &mut &mut Int) -> Unit { **p = 5 }
effect E { tail op go() -> Int; }
handler H(mut m: &mut Int) for E shared { tail go() { let s = &*self.m; w2(&mut self.m); *s } }
fn main() -> Int { let n = 0; let v = with c = H(&mut n) { c.go() }; v }
