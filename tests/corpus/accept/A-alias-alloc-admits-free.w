// corpus.md §5.J A-alias-alloc-admits-free ✅ a `pub fn` within `{ Alloc }` reserves a `Free` capability
// `Alloc` includes `Free`, so every op of a `Free` capability (which `reserve` charges as if performed, R-UnusedCap) is one of `Alloc`'s and the alias admits it (`bound::Bound::admits`, by inclusion; decision 5430's simplification). Before, R-Residual compared names. The reverse, `Alloc` under `{ Free }`, stays R-Residual.
//~ OUTCOME value 1
handler Keep for Free { tail free(p: Mem[_]) { discard p } }
limit al = names only {Alloc} ground {};
pub fn a[reserve fr: Free]() -> Int within al { 1 }
fn main() -> Int { with k = Keep { a[k]() } }
