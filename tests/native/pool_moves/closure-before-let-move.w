// A closure made before `let q = p` reads the pool after `q` grows.
struct N: forget copy { v: Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let f = || -> Int { gen_get[pn](g).v };
    let q = p;
    for i in 0..100 { let h = gen_new(q, N { v: i }); };
    let r = f();
    destroy q;
    r
}
