// corpus.md §5.W.3 R-entry-fact-ensured-ghost-of-a-signed-type ❌ R-EntryFact: `b` is an `Int`, so `result <= b` does not say that it is at least 0
//~ ERROR R-EntryFact @5
//~ UNCHECKED violation fact
fn need(x: Int) -> Int requires x >= 0 { x }
fn f(a: Int, b: Int) -> Int ensures result <= b { need(b); if a <= b { a } else { b } }
fn main() -> Int { let m = 0 -% 3; f(0, m) }
