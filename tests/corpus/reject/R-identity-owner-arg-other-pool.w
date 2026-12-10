// corpus.md §5.D.1 R-identity-owner-arg-other-pool ❌ R-Home: `val<r: region>(o: Pool[r; N], g: Gen[r] N)` given a pool `p` and a handle into another pool `q`: argument 1 fixes `r` to `p`
// Decisions 12875, 12876, 12886: once accepted, the kernel model refusing it. The written brand of an owner parameter is a region position, paired with the region of the owner passed (R-Home clause 6). Unchecked, `region-identity` reads `o`'s brand as the slot `r`, which `p` fixes, and fires at `g`.
//~ ERROR R-Home @11
//~ UNCHECKED violation region-identity
struct N: forget copy { v: Int }
fn val<r: region>[pn: Panic](o: Pool[r; N], g: Gen[r] N) -> Int { let v = gen_get[pn](g).v; destroy o; v }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let q = pool[al]();
    let g = gen_new(q, N { v: 1 });
    let n = val[pn](p, g);
    destroy q;
    n
}
