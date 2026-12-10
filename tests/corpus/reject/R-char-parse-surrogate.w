// corpus.md §5.W.26 R-char-parse-surrogate ❌ PARSE (R-Char): `\u{D800}` is a surrogate, no scalar value

// The lexer names the reason (systems.md §23.1, decision 4890).
//~ PARSE @5
fn main() -> Int { let c = '\u{D800}'; 0 }
