// A by-value `match` taking apart the struct holding its home's pool: the binder owns the pool, so a handle made before reads it after it grows through the binder.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
fn main[al: Alloc, pn: Panic]() -> Int {
    let s = S { q: pool[al]() };
    let g = gen_new(s.q, N { v: 1 });
    match s { S(q) => { for i in 0..100 { let h = gen_new(q, N { v: i }); }; let y = gen_get[pn](g).v; destroy q; y } }
}
