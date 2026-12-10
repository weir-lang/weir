// corpus.md §5.S.2 A-handle-mut-excl-recv-writes-state ✅ value 11: an exclusive receiver writes `*self.m`, the `&mut` its state holds, after reading it, and reads it again
// An `&mut` reached through an exclusive receiver's `self` keeps its uniqueness (decision 82; decision 7713): R-handle-mut-shared-recv-callee-writer's receiver made exclusive is written as before. Value 1 + 5 + 5.
//~ OUTCOME value 11
effect E { tail op go() -> Int; }
handler H(mut m: &mut Int) for E { tail go() { let v = *self.m; *self.m = 5; v +% *self.m } }
fn main() -> Int { let n = 1; let v = with c = H(&mut n) { c.go() }; v +% n }
