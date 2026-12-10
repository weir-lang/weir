// corpus.md §5.J R-alias-supply-owner-unseen ❌ R-BoundSupply: an unlimited function relays the pool it was handed to a function within `{ Alloc }`
// `mid` cannot see the pool's backing, and nothing holds `mid` within `soft`, so no call site holds the backing's row (R-BoundSupply clause 4; decision 4957). Unchecked, `effect-row` fires at the root backing's `block`.
//~ ERROR R-BoundSupply @10
//~ UNCHECKED violation effect-row
limit soft = names only {Alloc} ground {};
fn rt_p(p: &mut Pool[Int]) -> Int within soft {
    let g = gen_new(*p, 1);
    1
}
fn mid(p: &mut Pool[Int]) -> Int { rt_p(p) }
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let n = mid(&mut p);
    destroy p;
    n
}
