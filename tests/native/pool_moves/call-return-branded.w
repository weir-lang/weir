// A pool returned by a call (`Pool[r; N]`) is the pool moved in, in its region's cell: a handle made before reads it after 100 more nodes.
struct N: forget copy { v: Int }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let q = grow(p);
    let r = gen_get[pn](g).v;
    destroy q;
    r
}
