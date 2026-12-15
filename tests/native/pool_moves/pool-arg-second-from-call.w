// A pool returned by a call passed straight on as a callee's second parameter: the argument is stored into its region's cell before the call.
struct N: forget copy { v: Int }
fn pass<r: region>(p: Pool[r; N]) -> Pool[r; N] { p }
fn grow<r: region>(n: Int, p: Pool[r; N]) -> Pool[r; N] { for i in 0..n { let h = gen_new(p, N { v: i }); }; p }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let q = grow(100, pass(p));
    let r = gen_get[pn](g).v;
    destroy q;
    r
}
