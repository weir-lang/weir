// corpus.md §5.D.1 R-identity-owner-brand-lent-field ❌ W-Name: a struct's unbranded pool field lent to `mk<r: region>(p: &mut Pool[r; N]) -> Gen[r] N`: the callee names the lent owner's region by its brand, in its result, which no binder of the caller owns
// Decision 13019 (the second review's H1, opened by decision 13016): the call opened a fresh region for the unbranded owner and paired the brand with it, and the handle outlived `destroy w`. W-Name at the lend, as for a callee naming the parameter itself (R-Home clause 6). Unchecked, the handle is read after its pool was released.
//~ ERROR W-Name @10
//~ UNCHECKED violation region-liveness
struct N: forget copy { v: Int }
struct W: destruct { p: Pool[N] }
fn mk<r: region>(p: &mut Pool[r; N]) -> Gen[r] N { gen_new(*p, N { v: 3 }) }
fn main[al: Alloc, pn: Panic]() -> Int {
    let w = W { p: pool[al]() };
    let g = mk(&mut w.p);
    destroy w;
    gen_get[pn](g).v
}
