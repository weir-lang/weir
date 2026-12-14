// A pool given back by both arms of an `if`.
struct N: forget copy { v: Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let c = true;
    let q = if c { p } else { p };
    for i in 0..100 { let h = gen_new(q, N { v: i }); };
    let r = gen_get[pn](g).v;
    destroy q;
    r
}
