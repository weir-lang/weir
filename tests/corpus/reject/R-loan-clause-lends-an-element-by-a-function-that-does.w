// corpus.md §5.K.208 R-loan-clause-lends-an-element-by-a-function-that-does ❌ R-Loan: `get` lends an element of `p.t` through `at`, and `r` holds that loan when `p` is borrowed `&mut` and `p.t` written
// Found by breaking the self-hosted check: with a mutant of `lent_of` (handing.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct In: forget copy { u: Int, v: Int }
struct P: forget { a: Int, b: Int, q: In, t: Array[2] Int }
fn at(v: &Slice Int, i: usize) -> &{v[i]}
Int requires i < v.len { unsafe { ptr_ref(ptr_offset(slice_ptr(v), i)) } }
effect Gt { tail op get(p: &P) -> &{p.t[0]} Int; }
handler Hg for Gt { tail get(p: &P) { at(array_view(&p.t), 0usize) } }
fn u(p: &mut P) -> Int { let f = || -> Int { with h = Hg { let r = h.get(&(*p)); let z8 = &mut (*p); z8.a = 9; z8.q.u = 9; z8.t = [9, 9]; *r } }; f() }
fn main() -> Int { let o = P { a: 1, b: 2, q: In { u: 3, v: 4 }, t: [5, 6] }; u(&mut o) }
