// corpus.md §5.K.207 A-loan-op-given-own-field ✅ a clause lends its own field to an op of an instance it is given, and enters that instance again
// No clause keeps a borrow of its own state where its perform site lends it a place (R-HandOut clause 4). (decision 16727).
//~ OUTCOME value 2
struct R: forget copy { r: &Int, n: Int }
effect E { tail op o0() -> Int; tail op o1(x: &mut &Int) -> Int; }
handler G(n: Int) for E shared { tail o0() { self.n } tail o1(x: &mut &Int) { **x } }
effect F { tail op a() -> Int; }
handler H[e: E](mut g: R) for F { tail a() { e.o1(&mut self.g.r); e.o0() } }
fn main() -> Int { let z = 3; with e = G(2) { with h = H[e](R { r: &z, n: 1 }) { h.a() } } }
