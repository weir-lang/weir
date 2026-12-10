// corpus.md §5.J R-bound-root-main-lock ❌ R-BoundSupply: `main` runs within `ground {}` takes the root `Lock`
// The root `Lock`'s clause row is `{block}`, outside `ground {}`; `Lock` is root-only, so no handler of the program could stand in for it, and the root's supply is the only place its row is held. Unchecked, `effect-row` fires at `with_lock` (BoundHunt m10).
//~ ERROR R-BoundSupply @5
//~ UNCHECKED violation effect-row
fn main[l: Lock]() -> Int within ground {} { let m = mutex(5); l.with_lock(&m, |p: &mut Int| -> Int { *p }) }
