// An enum holding its home's pool in two variants at different offsets, grown through a borrowing `match` whose arms bind each: past the `match`, the pool is where the arm taken left it.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
enum O2: destruct { A(S[home]), B(Int, S[home]) }
fn main[al: Alloc, pn: Panic]() -> Int {
let o = B(3, S { q: pool[al]() }); let g = match &mut o { A(t) => gen_new(t.q, N { v: 1 }), B(_, t) => gen_new(t.q, N { v: 2 }) }; match &mut o { A(t) => { for i in 0..100 { let h = gen_new(t.q, N { v: i }); }; }, B(_, t) => { for i in 0..100 { let h = gen_new(t.q, N { v: i }); }; } }; let x = gen_get[pn](g).v; match o { A(t) => { destroy t }, B(_, t) => { destroy t } }; x
}
