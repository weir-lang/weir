// A closure made before the pool moves through a growing call reads it after.
struct N: forget copy { v: Int }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let f = || -> Int { gen_get[pn](g).v };
    let q = grow(p);
    let r = f();
    destroy q;
    r
}
