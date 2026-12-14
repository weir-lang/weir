// A pool moved through a call as a loop's `break` value.
struct N: forget copy { v: Int }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let q = loop { break grow(p) };
    let r = gen_get[pn](g).v;
    destroy q;
    r
}
