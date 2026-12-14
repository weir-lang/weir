// A by-value `Pool[r; N]` callee typing a handle `Gen[r] N`.
struct N: forget copy { v: Int }
fn f<r: region>[pn: Panic](p: Pool[r; N]) -> Int { let h: Gen[r] N = gen_new(p, N { v: 3 }); for i in 0..100 { let h = gen_new(p, N { v: i }); }; let x = gen_get[pn](h).v; destroy p; x }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let a = gen_get[pn](g).v;
    a +% f[pn](p)
}
