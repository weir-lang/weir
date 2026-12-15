// A by-value `Pool[N]` parameter moved through two calls, `let q = pass(pass(p))`: the inner call's result keeps its region into the outer call, so a closure made before reads the pool after `q` grows.
struct N: forget copy { v: Int }
fn pass<r: region>(p: Pool[r; N]) -> Pool[r; N] { p }
fn k[pn: Panic](p: Pool[N]) -> Int {
    let g = gen_new(p, N { v: 1 });
    let f = || -> Int { gen_get[pn](g).v };
    let q = pass(pass(p));
    for i in 0..100 { let h = gen_new(q, N { v: i }); };
    let x = f();
    destroy q;
    x
}
fn main[al: Alloc, pn: Panic]() -> Int { k[pn](pool[al]()) }
