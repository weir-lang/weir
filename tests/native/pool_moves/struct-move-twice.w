// An owned struct holding a pool moved twice.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
fn main[al: Alloc, pn: Panic]() -> Int {
    let s = S { q: pool[al]() };
    let g = gen_new(s.q, N { v: 1 });
    let t = s;
    for i in 0..100 { let h = gen_new(t.q, N { v: i }); };
    let r = gen_get[pn](g).v;
    destroy t;
    r
}
