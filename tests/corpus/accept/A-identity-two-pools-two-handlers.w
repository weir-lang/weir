// corpus.md §5.D.1 A-identity-two-pools-two-handlers ✅ R-identity-two-owner-main-read written as R-Home clause 15 asks: each pool in a handler of its own, a clause of each making a handle read in the inner `with` body, and one read in a clause of the other
// The diagnostic's rewrite: each instance's `_` is its pool's region, so every handle's type names the pool it lies in, natively too. Value 13.
//~ OUTCOME value 13
struct N: forget copy { v: Int }
effect Mk<T> { tail op mk(v: Int) -> T; }
effect Rd { tail op rd() -> Int; }
handler K(a: Pool[N]) for Mk<Gen[_] N> {
    tail mk(v: Int) { gen_new(self.a, N { v: v }) }
    finally { let m = self.a; destroy m }
}
handler R[pn: Panic](b: Pool[N], gb: Gen[_] N) for Rd {
    tail rd() { gen_get[pn](self.gb).v }
    finally { let m = self.b; destroy m }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let q = pool[al]();
    let gb = gen_new(q, N { v: 4 });
    with k = K(p) {
        with r = R[pn](q, gb) { let g = k.mk(3); gen_get[pn](g).v +% r.rd() +% 6 }
    }
}
