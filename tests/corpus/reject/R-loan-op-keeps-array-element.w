// corpus.md §5.K.155 R-loan-op-keeps-array-element ❌ R-Loan: an op keeps a borrow of an element of `*t: Array[1] S1` in an `Array[1] &Int`: arrays are one type only where their elements may be, so `t` gains no borrow of `p` that would excuse the write (decision 16261)
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct Tok: forget { x: Int, y: Int }
struct S1: forget { f: Tok, n: Int }
effect F { tail op go(q: &mut Array[1] &Int, a: keep &mut &mut Array[1] S1) -> Unit; }
handler H for F { tail go(q: &mut Array[1] &Int, a: &mut &mut Array[1] S1) { let e2 = array_mut(&mut (*(*a)), 0usize); let e4 = array_mut(&mut (*q), 0usize); (*e4) = &(*e2).f.x; } }
fn main() -> Int { let z = Tok { x: 7, y: 7 }; let u = Tok { x: 4, y: 4 }; let i3: Array[1] S1 = [S1 { f: u, n: 0 }]; let t: &mut Array[1] S1 = &mut i3; let p: Array[1] &Int = [&z.x];
{ with h = H { h.go(&mut p, &mut t) }; };
{ let e2 = array_mut(&mut (*t), 0usize); (*e2).f.x = 5; (); };
let r9 = { let e4 = array_ref(&p, 0usize); *(*e4) };
 r9 }
