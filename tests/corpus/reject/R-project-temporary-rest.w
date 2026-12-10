// corpus.md §5.L.16 R-project-temporary-rest ❌ W-ExplicitDrop

// The temporary `H` has no glue of its own, but the field left behind in it does (explicit-drop monitor).
//~ ERROR W-ExplicitDrop @9
//~ UNCHECKED violation explicit-drop
struct D: destruct { v: Int } drop { event("drop") }
struct H: destruct { n: Int, d: D }
fn make() -> H { H { n: 1, d: D { v: 2 } } }
fn main() -> Int { make().n }
//| struct H: destruct { n: Int, d: D }
//| make().n
