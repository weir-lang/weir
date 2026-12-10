// corpus.md §5.D.1 R-identity-owner-arg-new-pool ❌ R-Home: R-identity-owner-arg-other-pool with a new pool moved in for `o`: the new owner opens a fresh region, which fixes `r`, so `g`, a handle into `q`, is in another
// Decision 12886's hunt (spikes/r13000-home/routes, the `new` rows). Unchecked, `region-identity` reads `o`'s brand as `r`, fixed by the new pool, and fires at `g`.
//~ ERROR R-Home @10
//~ UNCHECKED violation region-identity
struct N: forget copy { v: Int }
fn val<r: region>[pn: Panic](o: Pool[r; N], g: Gen[r] N) -> Int { let v = gen_get[pn](g).v; destroy o; v }
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let g = gen_new(q, N { v: 1 });
    let n = val[pn](pool[al](), g);
    destroy q;
    n
}
