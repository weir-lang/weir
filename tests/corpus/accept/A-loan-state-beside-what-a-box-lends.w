// corpus.md §5.K.208 A-loan-state-beside-what-a-box-lends ✅ R-Loan: a handler is given a borrow of a field, a borrow into a box and one read out of the parameter, which it uses together (value 0)
// Found by breaking the self-hosted check: with a mutant of `Lending::held_apart` (excl.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 0
struct P: forget copy { a: Int, b: Int }
struct R: forget copy { r: &Int, n: Int }
effect E0 { tail op o0(x1: &Int) -> Int; tail op o1(x8: &mut P, x9: Int) -> &Int; tail op o2(x12: &mut &Int) -> P;}
handler H0(g0: &Int, mut g1: &mut Int, mut g2: &Int) for E0 { tail o0(x1: &Int) { let x2 = |x3: &mut &Int, x4: P| -> P { let x6 = P {a: x4.a,b: *self.g2}; x6 }; 0} tail o1(x8: &mut P, x9: Int) { let x11 = self.g2; x11 } tail o2(x12: &mut &Int) { let x13 = P {a: 7,b: *self.g1}; x13 } }
fn f0[al: Alloc, e0: E0](x14: &mut R) -> &mut Int { let x15 = new[al] P {a: *(*x14).r,b: e0.o0(&(*x14).n)}; with c19 = H0(&(*x14).n, &mut (*x15).a, &*(*x14).r) { let x20 = new[al] P {a: (*x14).n,b: *(*x14).r}; let x21 = c19.o0(&*(*x14).r); destroy x20;}; let x24 = &mut (*x14).n; destroy x15; x24 }
fn main() -> Int { 0}
