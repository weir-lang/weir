// corpus.md §5.L.12 R-variant-dup-field ❌ W-Name

// A variant names two of its fields `x`.
//~ ERROR W-Name @5
enum E: forget { V(x: Int, x: Bool) }
fn main() -> Int { 0 }
//| enum E: forget { V { x: Int, x: Bool } }
//| fn main() -> Int { 0 }
