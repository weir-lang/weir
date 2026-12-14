// A `with` body moving the pool through a growing call, read by a closure made outside: the pool stays in its cell.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
effect Nop { tail op nop() -> Int; }
handler Z() for Nop { tail nop() { 0 } }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let f = || -> Int { gen_get[pn](g).v };
    with z = Z() { let q = grow(p); for i in 0..100 { let h = gen_new(q, N { v: i }); }; let x = f() +% gen_get[pn](g).v; destroy q; x }
}
