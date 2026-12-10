// corpus.md §5.W.26 R-char-parse-unterminated ❌ PARSE (R-Char): an unterminated character literal

// The lexer names the reason (systems.md §23.1, decision 4890).
//~ PARSE @5
fn main() -> Int { let c = '\n; 0 }
