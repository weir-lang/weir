// corpus.md §5.W.26 R-char-parse-two ❌ PARSE (R-Char): a character literal of two characters; text is a string literal

// The lexer names the reason (systems.md §23.1, decision 4890).
//~ PARSE @5
fn main() -> Int { let c = 'ab'; 0 }
