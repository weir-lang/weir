// corpus.md §5.W.17 R-variant-lit-field-binder ❌ W-FieldLoop: `[f] {}` names a field binder

// `f` binds the fields of `P`, not a variant: `[f] {}` names no variant binder (W-FieldLoop clause 1). Unchecked, `f` is a field: ill-formed.
// --- shared setup ---
struct P: forget copy { a: Int, b: Int }
// --- case ---
//~ ERROR W-FieldLoop @9
//~ UNCHECKED ill-formed
fn main() -> Int { comptime for f in fields<P>() { let x = [f] {}; () }; 0 }
