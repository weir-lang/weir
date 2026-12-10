// corpus.md §5.N R-exit-parse-nonexhaustive ❌ W-Match
// Nearest reject to `A-exit-parse-result`: omitting the `Overflow` arm when matching on `ParseError` is rejected by W-Match.
//~ ERROR W-Match @7
enum ParseError: forget copy { BadDigit(u8), Overflow }

fn code(e: ParseError) -> u8 {
    match e {
        BadDigit(b) => b,
    }
}

fn main() -> u8 { code(Overflow) }
//| match err {
//|     ParseError::BadDigit(b) => b,
//| }                                                        // ERROR W-Match: non-exhaustive `match` on `ParseError`
