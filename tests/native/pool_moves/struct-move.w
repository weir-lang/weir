// A pool moved into an owned struct's field, the struct then moved.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let s = S { q: p };
    for i in 0..100 { let h = gen_new(s.q, N { v: i }); };
    let r = gen_get[pn](g).v;
    let t = s;
    destroy t;
    r
}
