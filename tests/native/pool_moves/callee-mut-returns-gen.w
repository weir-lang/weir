// A `&mut Pool[r; N]` callee returning `Gen[r] N`.
struct N: forget copy { v: Int }
fn fill<r: region>(o: &mut Pool[r; N]) -> Gen[r] N { for i in 0..100 { let h = gen_new(*o, N { v: i }); }; gen_new(*o, N { v: 7 }) }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let h = fill(&mut p);
    let r = gen_get[pn](g).v +% gen_get[pn](h).v;
    destroy p;
    r
}
