// A pool returned by a call, then a second pool: each region keeps its own cell.
struct N: forget copy { v: Int }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { p }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let q = grow(p);
    for i in 0..100 { let h = gen_new(q, N { v: i }); };
    let h = gen_new(q, N { v: 5 });
    let r = gen_get[pn](g).v +% gen_get[pn](h).v;
    destroy q;
    r
}
