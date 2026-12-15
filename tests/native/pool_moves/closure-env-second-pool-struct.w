// A closure made before a pool moves into an owned struct, with a second pool in scope: the closure's environment word for the moved pool (its second) learns the struct field's address.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
fn main[al: Alloc, pn: Panic]() -> Int {
    let a = pool[al]();
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let f = || -> Int { gen_get[pn](g).v };
    let s = S { q: p };
    for i in 0..100 { let h = gen_new(s.q, N { v: i }); };
    let r = f();
    destroy s;
    destroy a;
    r
}
