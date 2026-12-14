// corpus.md §5.D.1 R-identity-two-owner-third-pool ❌ W-Type, R-Home: R-identity-two-owner-handled's handler, its handled `Put<Gen[_] N>` handed a handle into a third pool, an owner of neither field
// Decision 12873 (the review's N12). With two owner fields sharing the instance's `_`, `region-identity` reads `_` as any one of their regions: unchecked, it fires at `put`'s argument, which lies in neither.
//~ ERROR R-Home @9
//~ ERROR W-Type @10
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
struct N: forget copy { v: Int }
effect Put<T> { tail op put(g: T) -> Int; }
handler K(a: Pool[N], b: Pool[N], ga: Gen[_] N) for Put<Gen[_] N> { tail put(g: Gen[_] N) { 1 } finally { let m = self.a; destroy m; let n = self.b; destroy n } }
fn main[al: Alloc]() -> Int { let p = pool[al](); let q = pool[al](); let ga = gen_new(p, N { v: 1 }); let gq = gen_new(q, N { v: 2 }); let n = with k = K(p, pool[al](), ga) { k.put(gq) }; destroy q; n }
