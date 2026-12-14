// A `&mut Pool[N]` callee growing the caller's pool.
struct N: forget copy { v: Int }
fn fill(o: &mut Pool[N]) -> Int { for i in 0..100 { let h = gen_new(*o, N { v: i }); }; 0 }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let z = fill(&mut p);
    let r = gen_get[pn](g).v;
    destroy p;
    r
}
