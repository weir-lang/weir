// A handle made through a borrowing `match` on an enum holding its home's pool, the enum then grown by a callee given `&mut`.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
enum O: destruct { Has(S[home]), Not }
fn mk1(o: &mut O[_]) -> Gen[_] N { match &mut *o { Has(t) => gen_new(t.q, N { v: 1 }), Not => loop { () } } }
fn growo(o: &mut O[_]) -> Unit { match &mut *o { Has(t) => { for i in 0..100 { let h = gen_new(t.q, N { v: i }); } }, Not => () } }
fn done(o: O[_]) -> Unit { match o { Has(t) => { destroy t }, Not => () } }
fn main[al: Alloc, pn: Panic]() -> Int {
let o = Has(S { q: pool[al]() }); let g = match &mut o { Has(t) => gen_new(t.q, N { v: 1 }), Not => loop { () } }; growo(&mut o); let x = gen_get[pn](g).v; done(o); x
}
