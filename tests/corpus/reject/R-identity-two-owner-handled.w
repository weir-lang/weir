// corpus.md §5.D.1 R-identity-two-owner-handled ❌ R-Home: a handler with two owner fields, both owning its `_` (R-Home clause 15), and a `Gen[_] N` field into the first pool answers `Mk<Gen[_] N>` with a handle into the second
// Decision 12870's accepted probe, refused since a handler has at most one owner field, as a struct has: the checker typed `k.mk(3)` `Gen[p] N` while the handle lay in the second pool, which native code then read in the first (decision 12885). Unchecked, `region-identity` reads that `_` as either pool and stays silent (value 7).
//~ ERROR R-Home @7
//~ UNCHECKED outcome
struct N: forget copy { v: Int }
effect Mk<T> { tail op mk(v: Int) -> T; }
handler K(a: Pool[N], b: Pool[N], ga: Gen[_] N) for Mk<Gen[_] N> {
    tail mk(v: Int) { gen_new(self.b, N { v: v }) }
    finally { let m = self.a; destroy m; let n = self.b; destroy n }
}
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let ga = gen_new(p, N { v: 1 });
    with k = K(p, pool[al](), ga) { let g = k.mk(3); 7 }
}
