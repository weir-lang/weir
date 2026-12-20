// A `with` body moving a pool into a struct, which a closure made outside the body reads: the closure's environment is its maker's (decision 14514), whose pool word the body is handed and stores again (decision 14515, refused by `weir build` before).
struct N: forget copy { v: Int }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
struct S: destruct { q: Pool[home; N] }
effect Nop { tail op nop() -> Int; }
handler Z() for Nop { tail nop() { 0 } }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let f = || -> Int { gen_get[pn](g).v };
    with z = Z() { let s = S { q: p }; for i in 0..100 { let h = gen_new(s.q, N { v: i }); }; let x = f(); let t = s; destroy t; x }
}
