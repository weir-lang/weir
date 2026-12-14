// An enum holding its home's pool moved into a struct's field, then grown by a callee given `&mut` to the field.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
enum O: destruct { Has(S[home]), Not }
enum O2: destruct { A(S[home]), B(Int, S[home]) }
fn growo(o: &mut O[_]) -> Unit { match &mut *o { Has(t) => { for i in 0..100 { let h = gen_new(t.q, N { v: i }); } }, Not => () } }
fn grow2(o: &mut O2[_]) -> Unit { match &mut *o { A(t) => { for i in 0..100 { let h = gen_new(t.q, N { v: i }); } }, B(_, t) => { for i in 0..100 { let h = gen_new(t.q, N { v: i }); } } } }
fn done(o: O[_]) -> Unit { match o { Has(t) => { destroy t }, Not => () } }
fn pass(o: O[_]) -> O[_] { o }
struct T: destruct { o: O[home] }
fn main[al: Alloc, pn: Panic]() -> Int {
let o = Has(S { q: pool[al]() }); let g = match &mut o { Has(t) => gen_new(t.q, N { v: 1 }), Not => loop { () } }; let w = T { o: o }; growo(&mut w.o); let x = gen_get[pn](g).v; destroy w; x
}
