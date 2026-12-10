// corpus.md §5.D.1 R-identity-nested-array-field-stored ❌ W-Type: `Out { i: In }`, `In`'s field `a: Array[1] Box[heap] P` replaced by an array of an arena box, handed to `f(o: Out)`
// Decision 12877 (mutants of the review's diff survived without it). Unchecked, `region-identity` fires at `f`'s entry: `Out`'s declaration types a field at a region through `In`'s array of boxes, so `Out` is walked where it is bound (decision 12873).
//~ ERROR W-Type @9
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
struct In: forget { a: Array[1] Box[heap] P }
struct Out: forget { i: In }
fn f(o: Out) -> Int { forget o; 1 }
fn main[al: Alloc]() -> Int { let a = arena[al](); let o = Out { i: In { a: [new[al] P { x: 1 }] } }; let old = with a { replace(&mut o.i.a, [new[a.alloc] P { x: 2 }]) }; forget old; let n = f(o); destroy a; n }
