// corpus.md §5.D.1 R-identity-owner-brand-lent-field-amb ❌ W-Name: R-identity-owner-brand-lent-field with the brand `_`: `mk(p: &mut Pool[_; N]) -> Gen[_] N`
// Decision 13019. The callee's body and result name the lent owner's region `_`. Unchecked, the handle is read after its pool was released.
//~ ERROR W-Name @10
//~ UNCHECKED violation region-liveness
struct N: forget copy { v: Int }
struct W: destruct { p: Pool[N] }
fn mk(p: &mut Pool[_; N]) -> Gen[_] N { gen_new(*p, N { v: 3 }) }
fn main[al: Alloc, pn: Panic]() -> Int {
    let w = W { p: pool[al]() };
    let g = mk(&mut w.p);
    destroy w;
    gen_get[pn](g).v
}
