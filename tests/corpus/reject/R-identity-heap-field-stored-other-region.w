// corpus.md §5.D.1 R-identity-heap-field-stored-other-region ❌ W-Type: a struct whose declaration types a field `Box[heap] P`, its field replaced by an arena box, handed to `f(s: S)`
// Decision 12873 (the review's N01). The checker refuses the `replace`. A store into a field is not observed where it happens, so `region-identity` walks `S` where it is next bound at a written type, its declaration typing a field at a region: unchecked, it fires at `f`'s entry.
//~ ERROR W-Type @8
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
struct S: forget { b: Box[heap] P }
fn f(s: S) -> Int { let n = s.b.x; forget s; n }
fn main[al: Alloc]() -> Int { let a = arena[al](); let s = S { b: new[al] P { x: 1 } }; let old = with a { replace(&mut s.b, new[a.alloc] P { x: 2 }) }; forget old; let n = f(s); destroy a; n }
