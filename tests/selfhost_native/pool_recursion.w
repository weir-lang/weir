// A recursion that makes a pool a level and hands on handles of two, now of its own and its caller's,
// now of its caller's two the other way round: no instance is one of more than it needs.
fn walk<r: region, s: region>[al: Alloc, pn: Panic](g: Gen[r] Int, h: Gen[s] Int, n: Int) -> Int {
    if n == 0 { gen_get[pn](g) *% 10 +% gen_get[pn](h) } else {
        let p = pool[al]();
        let i = gen_new(p, n);
        let v = if n == 2 { walk[al, pn](i, g, n -% 1) } else { walk[al, pn](h, i, n -% 1) };
        let w = gen_get[pn](g) +% gen_get[pn](h);
        destroy p;
        v *% 10 +% w
    }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let q = pool[al]();
    let g = gen_new(p, 6);
    let h = gen_new(q, 2);
    let v = walk[al, pn](g, h, 4);
    destroy p;
    destroy q;
    v
}
