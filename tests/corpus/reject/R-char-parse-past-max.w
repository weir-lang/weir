// corpus.md §5.W.26 R-char-parse-past-max ❌ PARSE (R-Char): `\u{110000}` is past `10FFFF`

// The lexer names the reason (systems.md §23.1, decision 4890).
//~ PARSE @5
fn main() -> Int { let c = '\u{110000}'; 0 }
