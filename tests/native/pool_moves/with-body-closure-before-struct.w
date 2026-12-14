// A `with` body's own closure made before the body moves the pool into a struct.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
effect Nop { tail op nop() -> Int; }
handler Z() for Nop { tail nop() { 0 } }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    with z = Z() { let f = || -> Int { gen_get[pn](g).v }; let s = S { q: p }; for i in 0..100 { let h = gen_new(s.q, N { v: i }); }; let x = f(); let t = s; destroy t; x }
}
