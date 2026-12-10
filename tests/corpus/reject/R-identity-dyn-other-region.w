// corpus.md §5.D.1 R-identity-dyn-other-region ❌ W-Type: `call(d: Box[heap] dyn fn() -> Int)` given a `dyn` box made in an arena
// Decision 12874 (a mutant of the review's diff survived without it). Unchecked, `region-identity` fires at `call`'s entry: the `dyn` box lies in the arena where its type names `heap`.
//~ ERROR W-Type @7
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
fn call(d: Box[heap] dyn fn() -> Int) -> Int { let n = d(); forget d; n }
fn main[al: Alloc]() -> Int { let a = arena[al](); let n = with a { call(dyn[a.alloc] || -> Int { 4 }) }; destroy a; n }
