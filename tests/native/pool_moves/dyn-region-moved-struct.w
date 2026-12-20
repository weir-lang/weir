// A `dyn` literal over a local pool's region, the pool moved into a struct and grown before the call.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
fn main[al: Alloc, fr: Free, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let b = dyn[al] fn[pk: Panic] |h: Gen[p] N| -> Int { gen_get[pk](h).v };
    let s = S { q: p };
    for i in 0..100 { let h = gen_new(s.q, N { v: i }); };
    let x = b[pn](g);
    destroy b;
    let t = s; destroy t;
    x
}
