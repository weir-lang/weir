// corpus.md §5.K.6 R-home-param-type ❌ W-Type

// A homed parameter type is still a type: an `Int` argument does not match `L`. A home-relative parameter type is still a type: `get` takes an `L`, not an `Int`.
//~ ERROR W-Type @8
//~ UNCHECKED ill-formed
struct L: forget { to: Ref[home] Int }
fn get(l: L) -> Int { *l.to }
fn main() -> Int { get(5) }
//| fn get(l: L) -> Int { *l.to }
//| fn main() -> Int { get(5) }
