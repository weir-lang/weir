// corpus.md §5.W.3 R-entry-fact-closure-made-before-test ❌ R-EntryFact, R-OverflowFact: a closure made before the test writes the field through its pointer when a callee calls it
//~ ERROR R-EntryFact @11
//~ ERROR R-OverflowFact @11
//~ UNCHECKED violation fact
struct N: forget { n: usize, m: usize }
fn need(x: usize) -> usize requires x < 10 { x }
fn ap(f: fn() -> Unit) -> Unit { f() }
fn main() -> usize {
    let acc = 0usize; let s = N { n: 5usize, m: 5usize }; let p = &mut s;
    if coin() { } else { () };
    let f = || -> Unit { { let o = replace(&mut p.n, 200usize); return } on_abort { () } };  if p.n < 10usize { ap(f); acc = acc +% add_proved(p.n, 1usize) +% need(p.n); } else { () };
    acc
}
