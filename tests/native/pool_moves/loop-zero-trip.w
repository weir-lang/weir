// A loop that runs no iteration around a pool moved through a call, then the outer pool moved.
struct N: forget copy { v: Int }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let s = 0;
    for i in 0..0 { let o = pool[al](); let k = gen_new(o, N { v: i }); let m = grow(o); s = s +% gen_get[pn](k).v; destroy m; };
    let q = grow(p);
    for i in 0..0 { let h = gen_new(q, N { v: i }); s = s +% gen_get[pn](g).v; };
    let r = gen_get[pn](g).v +% s;
    destroy q;
    r
}
