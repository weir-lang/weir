// corpus.md §5.J R-alias-supply-owner-backing-root ❌ R-BoundSupply: a pool whose backing is the root `Alloc` (row `{block}`) is handed to a function within `{ Alloc }`
// The owner carries its backing into the call, which refills through it, so the backing is supplied there (R-BoundSupply clause 2; decision 4957). Unchecked, `effect-row` fires at the refill's `block`.
//~ ERROR R-BoundSupply @12
//~ UNCHECKED violation effect-row
limit soft = names only {Alloc} ground {};
fn rt_p(p: &mut Pool[Int]) -> Int within soft {
    let g = gen_new(*p, 1);
    1
}
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let n = rt_p(&mut p);
    destroy p;
    n
}
