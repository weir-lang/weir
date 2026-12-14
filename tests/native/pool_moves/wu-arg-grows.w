// A pool returned by a call passed straight on to a callee that grows it: the argument is stored into its region's cell before the call, where the callee binds its parameter.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
fn wu<r: region>(p: Pool[r; N]) -> Pool[r; N] { let s = S { q: p }; match s { S(q) => q } }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let q = grow(wu(p));
    let r = gen_get[pn](g).v;
    destroy q;
    r
}
