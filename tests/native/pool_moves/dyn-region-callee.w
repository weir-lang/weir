// A `dyn` literal over a local pool's region, called by a function generic over the region.
struct N: forget copy { v: Int }
fn grow<r: region>(p: &Pool[r; N]) -> Unit { for i in 0..100 { let h = gen_new(*p, N { v: i }); } }
fn call<r: region>[pn: Panic](b: &Box[heap] dyn fn[pk: Panic](Gen[r] N) -> Int, g: Gen[r] N, p: &Pool[r; N]) -> Int {
    grow(p);
    b[pn](g)
}
fn main[al: Alloc, fr: Free, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 3 });
    let b = dyn[al] fn[pk: Panic] |h: Gen[p] N| -> Int { gen_get[pk](h).v +% 1 };
    let x = call[pn](&b, g, &p);
    destroy b;
    destroy p;
    x
}
