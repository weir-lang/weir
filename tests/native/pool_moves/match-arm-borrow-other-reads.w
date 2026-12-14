// A `match` whose arm not taken grows the pool through a borrow of the struct holding it: the taken arm finds the pool where it was before the `match`.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
enum E: forget copy { A, B }
fn main[al: Alloc, pn: Panic]() -> Int {
    let s = S { q: pool[al]() };
    let g = gen_new(s.q, N { v: 1 });
    let e = B;
    let x = match e { A => { let r = &mut s; for i in 0..100 { let h = gen_new(r.q, N { v: i }); }; 0 }, B => { for i in 0..100 { let h = gen_new(s.q, N { v: i }); }; gen_get[pn](g).v } };
    destroy s;
    x
}
