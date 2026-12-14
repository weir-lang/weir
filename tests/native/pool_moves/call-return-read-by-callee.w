// A pool returned by a call, read through a callee's `&Pool[r; N]`.
struct N: forget copy { v: Int }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn rd<r: region>[pn: Panic](o: &Pool[r; N], g: Gen[r] N) -> Int { gen_get[pn](g).v }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let q = grow(p);
    let r = rd[pn](&q, g);
    destroy q;
    r
}
