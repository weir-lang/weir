// corpus.md §5.M.4 R-parse-int-overflow ❌ PARSE (grammar)

// An integer literal fits in 64 bits.
//~ PARSE @5
fn main() -> Int { 99999999999999999999999 }
