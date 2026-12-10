// corpus.md §5.L.12 R-struct-lit-dup-field ❌ W-Arity, W-Name

// A struct literal gives `x` twice and `y` never (the interpreter would read a missing field).
//~ ERROR W-Arity @8
//~ ERROR W-Name @8
//~ UNCHECKED ill-formed
struct S: forget { x: Int, y: Int }
fn main() -> Int { let s = S { x: 1, x: 2 }; s.y }
//| struct S: forget { x: Int, y: Int }
//| fn main() -> Int { let s = S { x: 1, x: 2 }; s.y }
