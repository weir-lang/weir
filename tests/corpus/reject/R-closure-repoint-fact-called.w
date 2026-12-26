// corpus.md §5.K.34 R-closure-repoint-fact-called ❌ R-EntryFact: a closure called by name after its capture is pointed at the local it has a fact of
//~ ERROR R-EntryFact @5
//~ UNCHECKED violation fact
fn need(n: Int) -> Int requires n < 10 { n }
fn main() -> Int { let a = 1; let b = 2; let r = &mut a; let f = || -> Int { if b < 10 { *r = 100; need(b) } else { 0 } }; r = &mut b; f() }
