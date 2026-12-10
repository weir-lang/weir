// corpus.md §5.W.26 R-char-parse-hex-past-7f ❌ PARSE (R-Char): `\x80` is no single UTF-8 character: `\xHH` stops at `7F`

// The lexer names the reason (systems.md §23.1, decision 4890).
//~ PARSE @5
fn main() -> Int { let c = '\x80'; 0 }
