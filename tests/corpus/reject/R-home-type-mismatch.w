// corpus.md §5.K.5 R-home-type-mismatch ❌ W-Type

// A bare `L` is `L[_]`; a value homed in a local arena is not one. An unannotated `L` is `L[_]` (ambient home); a value homed in a local arena is not one.
//~ ERROR W-Type @9
struct P: forget { x: Int }
struct L: forget { to: Ref[home] P }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let l: L = L { to: alloc_ref(a, P { x: 4 }) };
    l.to.x
}
//| let l: L = L { to: alloc_ref(a, P { x: 4 }) }
//~ UNCHECKED violation region-identity
