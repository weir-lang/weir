// corpus.md §5.L.12 R-struct-dup-field ❌ W-Name

// A struct declares field `x` twice.
//~ ERROR W-Name @5
struct S: forget { x: Int, x: Bool }
fn main() -> Int { 0 }
//| struct S: forget { x: Int, x: Bool }
//| fn main() -> Int { 0 }
