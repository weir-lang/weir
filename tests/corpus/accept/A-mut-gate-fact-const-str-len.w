// corpus.md §5.K.196 A-mut-gate-fact-const-str-len ✅ R-OverflowFact: `str_len(GREETING)` of a `Str` `const` is the constant `5`, wherever it is read, so `str_len(GREETING) - 1` is proved (clause 2)
// (kills `src/check/facts.rs:2884:13: delete match arm ExprKind::Const(_, Some(v)) in Checker<'p>::len_term`, as of b3dd1345, under which the `const`'s length was no value of the fragment and `sub_proved` was R-OverflowFact) Value 4.
//~ OUTCOME value 4
const GREETING: Str = "hello";
fn main() -> usize { sub_proved(str_len(GREETING), 1usize) }
