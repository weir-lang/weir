// A pool returned by a call as `Pool[_; N]` is the pool moved in.
struct N: forget copy { v: Int }
fn grow(p: Pool[_; N]) -> Pool[_; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let q = grow(p);
    let r = gen_get[pn](g).v;
    destroy q;
    r
}
