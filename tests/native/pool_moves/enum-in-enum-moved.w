// An enum in an enum holding their home's pool, moved by a `let` and grown through nested borrowing `match`es.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
enum O: destruct { Has(S[home]), Not }
enum OO: destruct { In(O[home]), Out }
fn main[al: Alloc, pn: Panic]() -> Int {
let w = In(Has(S { q: pool[al]() })); let g = match &mut w { In(o) => match &mut *o { Has(t) => gen_new(t.q, N { v: 1 }), Not => loop { () } }, Out => loop { () } }; let w2 = w; match &mut w2 { In(o) => match &mut *o { Has(t) => { for i in 0..100 { let h = gen_new(t.q, N { v: i }); }; }, Not => () }, Out => () }; let x = gen_get[pn](g).v; match w2 { In(o) => match o { Has(t) => { destroy t }, Not => () }, Out => () }; x
}
