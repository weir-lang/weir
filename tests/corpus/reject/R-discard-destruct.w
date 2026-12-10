// corpus.md §5.M.2 R-discard-destruct ❌ R-Forget

// `discard` is for linear values; a destruct value's destructor must run (`destroy`). Unchecked, the explicit-drop monitor fires: the discarded value needs drop and was never destroyed.
//~ ERROR R-Forget @7
//~ UNCHECKED violation explicit-drop
struct G: destruct {} drop { event("drop:g") }
fn main() -> Unit { let g = G {}; discard g }
