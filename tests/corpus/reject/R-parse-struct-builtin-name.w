// corpus.md §5.M.4 R-parse-struct-builtin-name ❌ PARSE (W-Name)

// A struct cannot take a built-in type name (decision 58: `struct Int` made `Int` mean the struct nowhere).
//~ PARSE @5
struct Int: forget { x: Int }
fn main() -> Unit { () }
