// corpus.md §5.K.28 R-entry-int-param ❌ R-EntryFact

// `requires i < 10` on an `Int` parameter, called with 12: R-EntryFact at the call; unchecked, the `fact` monitor fires (the `Value::Int` arm of the entry-fact check, facts 4533).
//~ ERROR R-EntryFact @7
//~ UNCHECKED violation fact
fn f(i: Int) -> Int requires i < 10 { i }
fn main() -> Int { f(12) }
