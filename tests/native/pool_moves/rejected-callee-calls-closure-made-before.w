// A by-value callee growing the pool, then calling a closure its caller made before the call: the checker refuses it (R-Escape), so no native code reads the caller's cell meanwhile.
struct N: forget copy { v: Int }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
fn grow_then<r: region>(p: Pool[r; N], f: fn() -> Int) -> Int { for i in 0..100 { let h = gen_new(p, N { v: i }); }; let x = f(); destroy p; x }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let c = || -> Int { gen_get[pn](g).v };
    grow_then(p, c)
}
