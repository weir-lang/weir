// A closure made before an owned struct moves reads its pool after.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
fn main[al: Alloc, pn: Panic]() -> Int {
    let s = S { q: pool[al]() };
    let g = gen_new(s.q, N { v: 1 });
    let f = || -> Int { gen_get[pn](g).v };
    let t = s;
    for i in 0..100 { let h = gen_new(t.q, N { v: i }); };
    let r = f();
    destroy t;
    r
}
