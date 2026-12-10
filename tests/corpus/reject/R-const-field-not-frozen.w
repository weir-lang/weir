// corpus.md §5.W.16 R-const-field-not-frozen ❌ W-Const

// `Holder` is a `forget copy` struct, but its field is a `Ref`, which is not frozen, so neither is `Option<Holder>` (W-Const clause 1): the message names the field type. Static only.
// --- shared setup ---
struct P: forget { x: Int }
struct Holder: forget copy { r: Ref[heap] P }
// --- case ---
//~ ERROR W-Const @9
const H: Option<Holder> = None<Holder>;
fn main() -> Int { 1 }
//| const H: Option<Holder> = None;
