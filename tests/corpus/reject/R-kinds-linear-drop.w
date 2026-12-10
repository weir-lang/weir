// corpus.md §5.M.2 R-kinds-linear-drop ❌ R-Kinds

// A linear type is consumed explicitly; a destructor would make it destruct.
//~ ERROR R-Kinds @5
struct L: linear {} drop { event("x") }
fn main() -> Unit { let l = L {}; discard l }
