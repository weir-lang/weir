// A handle of one pool passed before a borrow of another whose region is `_`: the callee's two regions are two pools.
struct N: forget copy { v: Int }
fn call<r: region>[pn: Panic](g: Gen[r] N, q: &Pool[_; N]) -> Int {
    let k = gen_new(*q, N { v: 500 });
    gen_get[pn](g).v +% gen_get[pn](k).v
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let q = pool[al]();
    let g = gen_new(p, N { v: 3 });
    let x = call[pn](g, &q);
    destroy p;
    destroy q;
    x
}
