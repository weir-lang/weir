// As outside-with-body-struct-closure-outside, the body moving the pool into a nested `with`'s state.
struct N: forget copy { v: Int }
fn grow<r: region>(p: Pool[r; N]) -> Pool[r; N] { for i in 0..100 { let h = gen_new(p, N { v: i }); }; p }
effect Mk<T> { tail op mk(v: Int) -> T; }
handler K(a: Pool[N]) for Mk<Gen[_] N> {
    tail mk(v: Int) { gen_new(self.a, N { v: v }) }
    finally { let m = self.a; destroy m }
}
effect Nop { tail op nop() -> Int; }
handler Z() for Nop { tail nop() { 0 } }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 5 });
    let f = || -> Int { gen_get[pn](g).v };
    with z = Z() { with k = K(p) { for i in 0..100 { let h = k.mk(i); }; f() } }
}
