// corpus.md §5.K.6 R-wf-unknown-boxed-type ❌ W-Name

// Written types are checked under pointers; the binding is then typed as an error, so no W-Type follows (decision 98). A written type is checked under a pointer: `Nope` names no struct.
//~ ERROR W-Name @5
fn main() -> Int { let b: &Nope = 1; 0 }
//| let b: &Nope = 1
