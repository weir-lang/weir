// corpus.md §5.S.2 A-handle-mut-shared-recv-reborrow-reader ✅ value 6: R-handle-mut-shared-recv-callee-reader's neighbour, the reader handed `&*self.m`, a reborrow of the `&mut` the `shared` receiver's state holds
// A shared reborrow is a read (decision 82, K1; decision 7713).
//~ OUTCOME value 6
fn get(m: &Int) -> Int { *m }
effect E { tail op go() -> Int; }
handler H(mut m: &mut Int) for E shared { tail go() { let s = &*self.m; let a = get(&*self.m); *s +% a } }
fn main() -> Int { let n = 3; let v = with c = H(&mut n) { c.go() }; v }
