// corpus.md §5.K.208 R-loan-callee-may-enter-the-clause-that-lent ❌ R-Loan: an op is performed with a borrow through `*x9`, which may be state of that very handler
// Found by breaking the self-hosted check: with a mutant of `state` (entering.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @8
//~ UNCHECKED outcome
struct R: forget copy { r: &Int, n: Int }
struct W: forget { q: &mut &Int,}
effect E0 { tail op o2(x6: &mut &Int, x7: &Int) -> Int;}
fn f0[e0: E0](x9: W, x10: &mut R, x11: &mut Int) -> &Int { if if **x9.q == e0.o2(&mut *x9.q, &(*x10).n) { false } else { true } { let x16 = e0.o2(&mut (*x10).r, &*x11);} else {}; let x18 = &*x11; x18 }
fn main() -> Int { 0}
