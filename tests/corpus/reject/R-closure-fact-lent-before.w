// corpus.md §5.K.34 R-closure-fact-lent-before ❌ R-EntryFact: a closure uses a fact of `b` past a write through an `&mut b` taken before its literal
// What may change behind this code's path may behind the body's (R-OverflowFact clause 10; decision 15835).
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn ap(f: fn() -> Int) -> Int { f() }
fn need(n: Int) -> Int requires n < 4 { n }
fn main() -> Int {
    let b = 2; let c = &mut b;
    ap(|| -> Int { if b < 4 { *c = 5; need(b) } else { 0 } })
}
