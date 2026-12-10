// corpus.md §5.K.196 A-mut-gate-fact-block-literal-lets ✅ R-OverflowFact: `{ let k = 0u8; x }` is `x`: a block whose statements bind literals to names its tail does not read changes nothing the tail names, so `x < 10` proves the sum by `1` (clause 2)
// (kills `src/check/facts.rs:3352:5: replace inert_lets -> bool with false`, as of b3dd1345, under which a block with any statement was no value of the fragment and `add_proved` was R-OverflowFact) Value 8.
//~ OUTCOME value 8
fn f(x: u8) -> u8 requires x < 10u8 { add_proved({ let k = 0u8; x }, 1u8) }
fn main() -> Int { wrap<u8, Int>(f(7u8)) }
