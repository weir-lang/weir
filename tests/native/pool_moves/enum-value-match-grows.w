// A by-value `match` taking out of an enum the struct holding its home's pool, grown in the arm, where a handle made through a borrowing `match` reads it.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
enum O: destruct { Has(S[home]), Not }
fn mk1(o: &mut O[_]) -> Gen[_] N { match &mut *o { Has(t) => gen_new(t.q, N { v: 1 }), Not => loop { () } } }
fn growo(o: &mut O[_]) -> Unit { match &mut *o { Has(t) => { for i in 0..100 { let h = gen_new(t.q, N { v: i }); } }, Not => () } }
fn done(o: O[_]) -> Unit { match o { Has(t) => { destroy t }, Not => () } }
fn main[al: Alloc, pn: Panic]() -> Int {
let o = Has(S { q: pool[al]() }); let g = match &mut o { Has(t) => gen_new(t.q, N { v: 1 }), Not => loop { () } }; let x = match o { Has(t) => { for i in 0..100 { let h = gen_new(t.q, N { v: i }); }; let y = gen_get[pn](g).v; destroy t; y }, Not => 0 }; x
}
