// corpus.md §5.D.1 R-identity-two-owner-main-read ❌ R-Home: R-identity-two-owner-handled with the answer, a handle into the second pool the checker typed `Gen[p] N`, read in `main`
// Decision 12885's main-read-wrong-value.w: accepted at base, where `weir run` gave value 3 and native code read the first pool's node at the handle's index, value 1. Unchecked, value 3.
//~ ERROR R-Home @7
//~ UNCHECKED outcome
struct N: forget copy { v: Int }
effect Mk<T> { tail op mk(v: Int) -> T; }
handler K(a: Pool[N], b: Pool[N], ga: Gen[_] N) for Mk<Gen[_] N> {
    tail mk(v: Int) { gen_new(self.b, N { v: v }) }
    finally { let m = self.a; destroy m; let n = self.b; destroy n }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let ga = gen_new(p, N { v: 1 });
    with k = K(p, pool[al](), ga) { let g = k.mk(3); gen_get[pn](g).v }
}
