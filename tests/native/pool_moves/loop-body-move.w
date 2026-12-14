// A pool made, moved and destroyed in each iteration.
struct N: forget copy { v: Int }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn main[al: Alloc, pn: Panic]() -> Int {
    let s = 0;
    for i in 0..3 { let p = pool[al](); let g = gen_new(p, N { v: i }); let q = grow(p); s = s +% gen_get[pn](g).v; destroy q; };
    s
}
