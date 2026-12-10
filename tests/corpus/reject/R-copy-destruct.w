// corpus.md §5.K.3 R-copy-destruct ❌ R-Kinds

// bitcopy ⇒ destr = forget, even with no drop glue.
//~ ERROR R-Kinds @5
struct C: destruct copy { x: Int }
fn main() -> Unit { () }
//| struct C: destruct copy { x: Int }
