// A by-value `Pool[N]` parameter whose argument has no region (a call's result), its callee also given a borrow of the caller's parameter of the same name: the parameter's region is its own, so binding it leaves the caller's pool alone.
struct N: forget copy { v: Int }
fn mk[al: Alloc]() -> Pool[N] { pool[al]() }
fn use2[pn: Panic](p: Pool[N], o: &Pool[_; N], g: Gen[_] N) -> Int { destroy p; gen_get[pn](g).v }
fn f[al: Alloc, pn: Panic](p: Pool[N]) -> Int {
    let g = gen_new(p, N { v: 5 });
    let x = use2[pn](mk[al](), &p, g);
    for i in 0..100 { let h = gen_new(p, N { v: i }); };
    let y = gen_get[pn](g).v;
    destroy p;
    x +% y
}
fn main[al: Alloc, pn: Panic]() -> Int { f[al, pn](mk[al]()) }
