// corpus.md §5.D.1 R-identity-two-owner-clause-read ❌ R-Home: a handler with two pool fields owning its `_` reads its `Gen[_] N` field, a handle into the first pool, in a clause
// Decision 12885's clause-read.w: accepted at base, where `weir run` gave value 1 and native code, which finds a handle's pool by its type's region (the last owner field), halted "stale pool handle". A handler has one owner field (R-Home clause 15). Unchecked, value 1.
//~ ERROR R-Home @7
//~ UNCHECKED outcome
struct N: forget copy { v: Int }
effect Rd { tail op rd() -> Int; }
handler K[pn: Panic](a: Pool[N], b: Pool[N], ga: Gen[_] N) for Rd {
    tail rd() { gen_get[pn](self.ga).v }
    finally { let m = self.a; destroy m; let n = self.b; destroy n }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let ga = gen_new(p, N { v: 1 });
    with k = K[pn](p, pool[al](), ga) { k.rd() }
}
