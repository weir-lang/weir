// corpus.md §5.W.3 R-entry-fact-closure-body-outer ❌ R-EntryFact: no fact of the code around a closure holds where its body starts: `i` is 0 where `g` is made and first called, and 9 at its second call
//~ ERROR R-EntryFact @5
//~ UNCHECKED violation fact
fn need(n: Int) -> Int requires n < 4 { n }
fn main() -> Int { let i = 0; let g = || -> Int { need(i) }; let a = g(); i = 9; g() }
