// corpus.md §5.S.3 R-loan-two-muts-of-one-value-that-may-be-one ❌ R-Loan: one field twice; the other field once the first `&mut` was put there; a value of its own given to the name between; a branch that went by the other field (R-Loan clause 30)
//~ ERROR R-Loan @11
//~ ERROR R-Loan @12
//~ ERROR R-Loan @13
//~ ERROR R-Loan @14
//~ UNCHECKED violation noalias
struct P: forget { v: Int }
struct H: forget { l: &mut P, r: &mut P }
fn two(l: &mut P, r: &mut P) -> H { H { l: l, r: r } }
fn both(p: &mut P, q: &mut P) -> Unit { p.v = 8; q.v = 7; p.v = 9; }
fn same(h: &mut H) -> Unit { let l = &mut *h.l; let r = &mut *h.l; both(l, r) }
fn put(h: &mut H) -> Unit { let l = &mut *h.l; h.r = l; let r = &mut *h.r; both(&mut *h.l, r) }
fn anew(s: &mut P, u: &mut P) -> Unit { let h = two(&mut *s, &mut *u); let l = &mut *h.l; h = two(&mut *u, &mut *s); let r = &mut *h.r; both(l, r) }
fn either(c: Bool, h: &mut H) -> Unit { let l = if c { &mut *h.l } else { &mut *h.r }; let r = &mut *h.r; both(l, r) }
fn main() -> Int { let s = P { v: 1 }; let u = P { v: 2 }; let h = two(&mut s, &mut u); same(&mut h); put(&mut h); either(false, &mut h); anew(&mut s, &mut u); s.v }
