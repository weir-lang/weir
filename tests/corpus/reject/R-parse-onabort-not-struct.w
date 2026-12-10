// corpus.md §5.M.4 R-parse-onabort-not-struct ❌ PARSE (grammar)

// `#[on_abort = …]` designates a struct's canonical consumer; it applies to nothing else.
//~ PARSE @6
#[on_abort = g]
fn main() -> Unit { () }
