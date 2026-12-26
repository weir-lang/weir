// corpus.md §5.K.34 R-closure-repoint-fact-through ❌ R-EntryFact: the capture is pointed at another local through an `&mut` of it
//~ ERROR R-EntryFact @5
//~ UNCHECKED violation fact
fn need(n: Int) -> Int requires n < 10 { n }
fn main() -> Int { let a = 1; let b = 2; let r = &mut a; let q = &mut r; let f = || -> Int { if b < 10 { **q = 100; need(b) } else { 0 } }; *q = &mut b; f() }
