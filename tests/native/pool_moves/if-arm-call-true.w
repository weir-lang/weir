// An `if` whose taken arm moves the pool through a growing call, the other giving it back as is.
struct N: forget copy { v: Int }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let c = true;
    let q = if c { grow(p) } else { p };
    for i in 0..100 { let h = gen_new(q, N { v: i }); };
    let r = gen_get[pn](g).v;
    destroy q;
    r
}
