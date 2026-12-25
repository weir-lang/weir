// corpus.md §5.W.16 R-const-field-not-frozen ❌ W-Const

// `Holder` is a `forget copy` struct, but its field is a `Ref`, which is not frozen, so neither is `Option<Holder>` (W-Const clause 1): the message names the field type. Written `None` it would own nothing (A-const-empty-variant); a call may answer a `Some`. Static only.
// --- shared setup ---
struct P: forget { x: Int }
struct Holder: forget copy { r: Ref[heap] P }
fn none() -> Option<Holder> { None<Holder> }
// --- case ---
//~ ERROR W-Const @10
const H: Option<Holder> = none();
fn main() -> Int { 1 }
//| const H: Option<Holder> = none();
