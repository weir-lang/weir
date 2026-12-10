// corpus.md §5.S.2 R-handle-mut-shared-recv-callee-reader ❌ W-Type, R-SharedState: in a `shared` receiver's clause, `get(&mut self.m)` hands a reader an `&mut` to the state's `&mut`, which nothing writes (the `shared` twin A-loan-state-mut-field-reader dropped)
// K1′ rejects the `&mut` of the state itself, reader or writer (decision 82; decision 7713); no monitor fires. Neighbour: A-handle-mut-shared-recv-reborrow-reader, which hands the reader `&*self.m`.
//~ ERROR R-SharedState @7
//~ ERROR W-Type @7
fn get(m: &mut &mut Int) -> Int { **m }
effect E { tail op go() -> Int; }
handler H(mut m: &mut Int) for E shared { tail go() { let s = &*self.m; let a = get(&mut self.m); *s -% a } }
fn main() -> Int { let n = 3; let v = with c = H(&mut n) { c.go() }; v }
