// A by-value `Pool[N]` parameter moved by `let q = if c { p } else { p }`: `q` is the pool in the parameter's cell, so a closure made before reads it after `q` grows.
struct N: forget copy { v: Int }
fn k[pn: Panic](p: Pool[N]) -> Int {
    let g = gen_new(p, N { v: 1 });
    let c = true;
    let f = || -> Int { gen_get[pn](g).v };
    let q = if c { p } else { p };
    for i in 0..100 { let h = gen_new(q, N { v: i }); };
    let x = f();
    destroy q;
    x
}
fn main[al: Alloc, pn: Panic]() -> Int { k[pn](pool[al]()) }
