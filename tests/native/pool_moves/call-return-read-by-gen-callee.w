// A pool returned by a call, read by a callee taking `Gen[_] N`.
struct N: forget copy { v: Int }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn rd[pn: Panic](g: Gen[_] N) -> Int { gen_get[pn](g).v }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let q = grow(p);
    let r = rd[pn](g);
    destroy q;
    r
}
