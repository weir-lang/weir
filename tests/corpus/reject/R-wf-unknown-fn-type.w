// corpus.md §5.K.6 R-wf-unknown-fn-type ❌ W-Name

// Written types are checked inside `fn(…)` types; no W-Type follows (decision 98). A written type is checked inside `fn(…)` parameter types.
//~ ERROR W-Name @5
fn main() -> Int { let g: fn(Nope) -> Int = |x: Int| -> Int { x }; 0 }
//| let g: fn(Nope) -> Int = |x: Int| -> Int { x }
