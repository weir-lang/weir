// corpus.md §5.W.3 R-entry-fact-callee-binds-name-again ❌ R-EntryFact: a callee that binds another local of its parameter's name still writes through the parameter
//~ ERROR R-EntryFact @7
//~ UNCHECKED violation fact
struct V: forget copy { n: Int }
fn need(x: Int) -> Int requires x < 10 { x }
fn b(v: &mut Int) -> Unit { *v = 99; let v = 1; () }
fn main() -> Int { let x = 3; if x < 10 { b(&mut x); need(x) } else { 0 } }
