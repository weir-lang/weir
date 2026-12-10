// corpus.md §5.M.4 R-parse-unterminated-string ❌ PARSE (grammar)

// A string literal is closed on its line.
//~ PARSE @5
fn main() -> Unit { event("abc) }
