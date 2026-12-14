// A pool moved into a handler's state, grown by its clauses.
struct N: forget copy { v: Int }
effect Mk<T> { tail op mk(v: Int) -> T; }
handler K(a: Pool[N]) for Mk<Gen[_] N> {
    tail mk(v: Int) { gen_new(self.a, N { v: v }) }
    finally { let m = self.a; destroy m }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g0 = gen_new(p, N { v: 5 });
    with k = K(p) { for i in 0..100 { let h = k.mk(i); }; let g = k.mk(3); gen_get[pn](g).v +% gen_get[pn](g0).v }
}
