// corpus.md §5.M.4 R-parse-pub-not-fn ❌ PARSE (grammar)

// `pub` marks a function whose callback envelopes are declared (R-Envelope-Decl); nothing else is `pub`.
//~ PARSE @5
pub struct P: forget { x: Int }
fn main() -> Unit { () }
