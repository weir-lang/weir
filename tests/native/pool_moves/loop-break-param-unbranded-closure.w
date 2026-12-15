// A by-value `Pool[N]` parameter moved by `let q = loop { break p }` (a value that carries no region, so the binding takes the checker's): a closure made before reads the pool after `q` grows.
struct N: forget copy { v: Int }
fn k[pn: Panic](p: Pool[N]) -> Int {
    let g = gen_new(p, N { v: 1 });
    let f = || -> Int { gen_get[pn](g).v };
    let q = loop { break p };
    for i in 0..100 { let h = gen_new(q, N { v: i }); };
    let x = f();
    destroy q;
    x
}
fn main[al: Alloc, pn: Panic]() -> Int { k[pn](pool[al]()) }
