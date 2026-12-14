// A pool that never moves: the ordinary shape.
struct N: forget copy { v: Int }
fn rd<r: region>[pn: Panic](o: &Pool[r; N], g: Gen[r] N) -> Int { gen_get[pn](g).v }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    for i in 0..100 { let h = gen_new(p, N { v: i }); };
    gen_set[pn](g, N { v: 5 });
    let r = rd[pn](&p, g) +% (*[pn] g).v;
    destroy p;
    r
}
