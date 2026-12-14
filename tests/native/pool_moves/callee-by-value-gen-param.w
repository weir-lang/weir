// A by-value `Pool[N]` callee typing a handle by its parameter's region.
struct N: forget copy { v: Int }
fn f[pn: Panic](p: Pool[N]) -> Int { let h: Gen[p] N = gen_new(p, N { v: 3 }); for i in 0..100 { let h = gen_new(p, N { v: i }); }; let x = gen_get[pn](h).v; destroy p; x }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let a = gen_get[pn](g).v;
    a +% f[pn](p)
}
