// corpus.md §5.W.16 A-const-fact-term ✅ R-OverflowFact: a proved addition relies on a `const`'s value

// Under `x < 50u8`, `add_proved(x, LIMIT)` stays within `u8` only because `LIMIT` is 200: the fact fragment reads the value (R-const-fact-overflow is the twin with 210). Value 249.
//~ OUTCOME value 249
const LIMIT: u8 = 200u8;
fn bump(x: u8) -> u8 { if x < 50u8 { add_proved(x, LIMIT) } else { x } }
fn main() -> u8 { bump(49u8) }
//| const LIMIT: u8 = 200;
//| fn bump(x: u8) -> u8 { if x < 50 { x + LIMIT } else { x } }
