// corpus.md §5.W.17 R-variant-lit-struct-fields ❌ W-FieldLoop: `[v] {}` over the one variant of a struct with a field

// A struct's one variant has the struct's fields as its payload (W-FieldLoop clause 1), so `[v] {}` over `P` is refused (clause 5). Unchecked, `P`'s field has no value: ill-formed.
// --- shared setup ---
struct P: forget copy { a: Int }
// --- case ---
//~ ERROR W-FieldLoop @9
//~ UNCHECKED ill-formed
fn main() -> Int { comptime for v in variants<P>() { let s = [v] {}; () }; 0 }
