// An `if` whose last arm, not taken, grows the pool through a borrow of the struct holding it: past the `if`, the pool is read where it was before.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
fn main[al: Alloc, pn: Panic]() -> Int {
    let s = S { q: pool[al]() };
    let g = gen_new(s.q, N { v: 1 });
    let c = true;
    if c { () } else { let r = &mut s; for i in 0..100 { let h = gen_new(r.q, N { v: i }); } };
    for i in 0..100 { let h = gen_new(s.q, N { v: i }); };
    let x = gen_get[pn](g).v;
    destroy s;
    x
}
