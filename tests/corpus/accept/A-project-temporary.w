// corpus.md §5.L.2 A-project-temporary ✅ W-Type

// A field of a call result or of a block value is read from a temporary; the rest of the temporary dies there.
//~ OUTCOME value 15
struct S: forget { x: Int }
fn mk() -> S { S { x: 7 } }
fn main() -> Int { mk().x +% { S { x: 8 } }.x }
//| mk().x + { S { x: 8 } }.x   // value 15
