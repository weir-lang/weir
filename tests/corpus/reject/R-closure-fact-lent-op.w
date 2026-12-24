// corpus.md §5.K.34 R-closure-fact-lent-op ❌ R-EntryFact: as R-closure-fact-lent-before, the closure an operation's argument
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn need(n: Int) -> Int requires n < 4 { n }
effect G { tail op run(f: fn() -> Int) -> Int; }
handler H for G { tail run(f: fn() -> Int) { f() } }
fn main() -> Int {
    let z = 3; let r = &mut z;
    with g = H { g.run(|| -> Int { if z < 4 { *r = 5; need(z) } else { 0 } }) }
}
