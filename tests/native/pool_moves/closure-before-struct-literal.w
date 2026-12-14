// A closure made before `S { q: p }` reads the pool after the field grows.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let f = || -> Int { gen_get[pn](g).v };
    let s = S { q: p };
    for i in 0..100 { let h = gen_new(s.q, N { v: i }); };
    let r = f();
    let t = s; destroy t;
    r
}
