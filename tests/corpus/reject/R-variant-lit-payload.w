// corpus.md §5.W.17 R-variant-lit-payload ❌ W-FieldLoop: `[v] {}` over an enum one variant of which has a payload field

// The loop is checked once, over an abstract variant, so `[v] {}` is refused when any variant of `Shape` has a payload field, here `Seg` (W-FieldLoop clause 5). Unchecked, `Dot`'s iteration builds `Dot` and `Seg`'s has no value for its field: ill-formed.
// --- shared setup ---
enum Shape: forget copy { Dot, Seg(Int) }
// --- case ---
//~ ERROR W-FieldLoop @9
//~ UNCHECKED ill-formed
fn main() -> Int { comptime for v in variants<Shape>() { let s = [v] {}; () }; 0 }
