// A `dyn` literal returning a handle of a local pool's region, made in the pool.
struct N: forget copy { v: Int }
fn main[al: Alloc, fr: Free, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 4 });
    let b = dyn[al] fn[pk: Panic] |h: Gen[p] N| -> Gen[p] N { let v = gen_get[pk](h).v; h };
    let k = b[pn](g);
    let x = gen_get[pn](k).v;
    destroy b;
    destroy p;
    x
}
