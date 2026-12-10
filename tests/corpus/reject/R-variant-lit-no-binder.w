// corpus.md §5.W.17 R-variant-lit-no-binder ❌ W-FieldLoop: `[v] {}` outside any binder

// No `comptime for` or `comptime match` binds `v` (W-FieldLoop clause 1). Unchecked, `v` is no binder in scope: ill-formed.
// --- shared setup ---
enum Colour: forget copy { R, G }
// --- case ---
//~ ERROR W-FieldLoop @9
//~ UNCHECKED ill-formed
fn main() -> Colour { [v] {} }
