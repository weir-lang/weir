// corpus.md §5.D.1 R-identity-two-owner-handled-escape ❌ R-Escape, R-Home: a handler with two pool fields branded with its `_` answers `mk` with a handle into the second, carried out of the `with` past `finally`'s destroy of both pools, and read
// Decision 12870. The checker types the handle `Gen[p] N`, which mentions `p`, ending with the `with`: R-Escape there, whichever pool the handle lies in, and at the read, the handle depending on the ended instance `k`.
//~ ERROR R-Escape @14
//~ ERROR R-Escape @15
struct N: forget copy { v: Int }
effect Mk<T> { tail op mk(v: Int) -> T; }
handler K[pn: Panic](a: Pool[N], b: Pool[N], ga: Gen[_] N) for Mk<Gen[_] N> {
    tail mk(v: Int) { gen_new(self.b, N { v: v +% gen_get[pn](self.ga).v }) }
    finally { let m = self.a; destroy m; let n = self.b; destroy n }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let ga = gen_new(p, N { v: 1 });
    let g = with k = K[pn](p, pool[al](), ga) { k.mk(3) };
    gen_get[pn](g).v
}
//~ UNCHECKED violation region-liveness
//~ ERROR R-Home @7
