// A closure's by-value `Pool[N]` parameter named as its maker's by-value pool parameter, whose pool the closure reads: binding the closure's parameter leaves the maker's pool alone.
struct N: forget copy { v: Int }
fn mk[al: Alloc]() -> Pool[N] { pool[al]() }
fn f[al: Alloc, pn: Panic](p: Pool[N]) -> Int {
    let g = gen_new(p, N { v: 5 });
    let c = |p: Pool[N]| -> Int { destroy p; gen_get[pn](g).v };
    let x = c(mk[al]());
    for i in 0..100 { let h = gen_new(p, N { v: i }); };
    let y = gen_get[pn](g).v;
    destroy p;
    x +% y
}
fn main[al: Alloc, pn: Panic]() -> Int { f[al, pn](mk[al]()) }
