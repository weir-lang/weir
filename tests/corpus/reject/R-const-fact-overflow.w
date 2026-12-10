// corpus.md §5.W.16 R-const-fact-overflow ❌ R-OverflowFact

// A-const-fact-term with `LIMIT = 210u8`: `49 + 210` leaves `u8`, and the fact fragment, reading the value, cannot prove the addition.
//~ ERROR R-OverflowFact @6
const LIMIT: u8 = 210u8;
fn bump(x: u8) -> u8 { if x < 50u8 { add_proved(x, LIMIT) } else { x } }
fn main() -> u8 { bump(49u8) }
//| const LIMIT: u8 = 210;
//| fn bump(x: u8) -> u8 { if x < 50 { x + LIMIT } else { x } }
