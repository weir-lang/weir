// corpus.md §5.D.1 R-identity-nested-generic-field-stored ❌ W-Type: `Out { w: W<Box[heap] P> }`, `W<T>`'s field `v: T` replaced by an arena box, handed to `f(o: Out)`
// Decision 12877 (mutants of the review's diff survived without it). Unchecked, `region-identity` fires at `f`'s entry: `Out`'s declaration types a field at a region through `W`'s type argument, so `Out` is walked where it is bound (decision 12873).
//~ ERROR W-Type @9
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
struct W<T: forget>: forget { v: T }
struct Out: forget { w: W<Box[heap] P> }
fn f(o: Out) -> Int { let n = o.w.v.x; forget o; n }
fn main[al: Alloc]() -> Int { let a = arena[al](); let o = Out { w: W<Box[heap] P> { v: new[al] P { x: 1 } } }; let old = with a { replace(&mut o.w.v, new[a.alloc] P { x: 2 }) }; forget old; let n = f(o); destroy a; n }
