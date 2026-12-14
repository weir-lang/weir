// `gen_set` and `gen_free` after the pool moved through a call.
struct N: forget copy { v: Int }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let h = gen_new(p, N { v: 2 });
    let q = grow(p);
    gen_set[pn](g, N { v: 4 });
    gen_free[pn](q, h);
    let r = gen_get[pn](g).v;
    destroy q;
    r
}
