// A closure a `with` body yields (its environment copied into the installer's frame) reads the pool after `S { q: p }`.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
effect Nop { tail op nop() -> Int; }
handler Z() for Nop { tail nop() { 0 } }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let f = with z = Z() { || -> Int { gen_get[pn](g).v } };
    let s = S { q: p };
    for i in 0..100 { let h = gen_new(s.q, N { v: i }); };
    let x = f();
    let t = s; destroy t;
    x
}
