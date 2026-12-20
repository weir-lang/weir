// A `dyn` literal whose parameter type names a local pool's region: its instance finds the pool its maker passes (decision 14518, refused by `weir build` before).
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
fn main[al: Alloc, fr: Free, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let b = dyn[al] fn[pk: Panic] |h: Gen[p] N| -> Int { gen_get[pk](h).v };
    let x = b[pn](g);
    destroy b;
    destroy p;
    x
}
