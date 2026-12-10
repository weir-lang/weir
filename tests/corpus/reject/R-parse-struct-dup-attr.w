// corpus.md §5.M.4 R-parse-struct-dup-attr ❌ PARSE (W-Name)

// A struct attribute is written once (decision 58: a repeat used to win silently).
//~ PARSE @5
struct P: forget fix fix { x: Int }
fn main() -> Unit { () }
