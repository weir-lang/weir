// corpus.md §5.W.26 R-char-parse-unknown-escape ❌ PARSE (R-Char): an unknown escape

// The lexer names the reason (systems.md §23.1, decision 4890).
//~ PARSE @5
fn main() -> Int { let c = '\q'; 0 }
