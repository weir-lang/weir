// A struct holding an enum holding its home's pool, moved by a `let` and grown through a borrowing `match` on the moved field.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
enum O: destruct { Has(S[home]), Not }
struct T: destruct { o: O[home] }
fn main[al: Alloc, pn: Panic]() -> Int {
let w = T { o: Has(S { q: pool[al]() }) }; let g = match &mut w.o { Has(t) => gen_new(t.q, N { v: 1 }), Not => loop { () } }; let w2 = w; match &mut w2.o { Has(t) => { for i in 0..100 { let h = gen_new(t.q, N { v: i }); }; }, Not => () }; let x = gen_get[pn](g).v; destroy w2; x
}
