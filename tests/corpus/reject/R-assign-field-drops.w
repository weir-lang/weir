// corpus.md §5.M.2 R-assign-field-drops ❌ W-ExplicitDrop

// Assigning over a field of destruct type drops the old value without `destroy` (explicit-drop monitor).
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct G: destruct {} drop { event("drop:g") }
struct S: destruct { g: G }
fn main() -> Unit { let s = S { g: G {} }; s.g = G {}; destroy s }
