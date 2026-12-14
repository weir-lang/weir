// An enum holding its home's pool passed by value to a callee that returns it, then grown through a borrowing `match`.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
enum O: destruct { Has(S[home]), Not }
fn pass(o: O[_]) -> O[_] { o }
fn main[al: Alloc, pn: Panic]() -> Int {
let o = Has(S { q: pool[al]() }); let g = match &mut o { Has(t) => gen_new(t.q, N { v: 1 }), Not => loop { () } }; let o2 = pass(o); match &mut o2 { Has(t) => { for i in 0..100 { let h = gen_new(t.q, N { v: i }); }; }, Not => () }; let x = gen_get[pn](g).v; match o2 { Has(t) => { destroy t }, Not => () }; x
}
