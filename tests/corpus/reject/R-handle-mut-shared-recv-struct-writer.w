// corpus.md §5.S.2 R-handle-mut-shared-recv-struct-writer ❌ W-Type, R-Loan, R-SharedState: R-handle-mut-shared-recv-callee-writer with the state a struct holding the `&mut`, `w3(&mut self.h)` (hunt b14)
// `&mut self.h` reaches an `&mut` through a `shared` receiver's state: W-Type (decision 82, K1′; decision 7713). Unchecked, frozen-referent reports the read. Neighbour: A-handle-mut-excl-recv-writes-state.
//~ ERROR R-Loan @10
//~ ERROR R-SharedState @10
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn w3(p: &mut S2) -> Unit { *(*p).r = 5 }
effect E { tail op go() -> Int; }
handler H(mut h: S2) for E shared { tail go() { let s = &*self.h.r; w3(&mut self.h); *s } }
fn main() -> Int { let n = 0; let v = with c = H(S2 { r: &mut n }) { c.go() }; v }
