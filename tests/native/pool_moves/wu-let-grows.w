// A pool taken out of a struct by a by-value `match` in a callee and returned: the result, bound by a `let`, is stored into its region's cell, where a handle made before reads it after it grows.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
fn wu<r: region>(p: Pool[r; N]) -> Pool[r; N] { let s = S { q: p }; match s { S(q) => q } }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let q = wu(p);
    for i in 0..100 { let h = gen_new(q, N { v: i }); };
    let r = gen_get[pn](g).v;
    destroy q;
    r
}
