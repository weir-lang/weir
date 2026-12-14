// A closure made before `with K(p)` reads the pool the handler's clauses grew.
struct N: forget copy { v: Int }
effect Mk<T> { tail op mk(v: Int) -> T; }
handler K(a: Pool[N]) for Mk<Gen[_] N> {
    tail mk(v: Int) { gen_new(self.a, N { v: v }) }
    finally { let m = self.a; destroy m }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 5 });
    let f = || -> Int { gen_get[pn](g).v };
    with k = K(p) { for i in 0..100 { let h = k.mk(i); }; f() }
}
