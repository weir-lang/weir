// corpus.md §5.W.3 R-entry-fact-captured-mut-points-elsewhere-when-run ❌ R-EntryFact: `c` is set to `(*q).p` after the closure that writes `*c` between its test and its call was made
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
struct I: forget { p: Int, q: Int }
struct B: forget { i: I, p: Int, q: Int }
struct M: forget { m: &mut Int, k: Int }
fn wrr(p: &mut &mut Int) -> Unit { **p = 5 }
fn id(b: &mut B) -> &mut {b} B { b }
fn need(n: Int) -> Int requires n < 4 { n }
fn ap(f: fn() -> Int) -> Int { f() }
fn go(par: &mut B) -> Int { let a = 1; let q = &mut (*par).i; let c = &mut a; let f = || -> Int { if (*par).i.p < 4 { *c = 5; need((*par).i.p) } else { 0 } }; c = &mut (*q).p; ap(f) }
fn main() -> Int { let b = B { i: I { p: 2, q: 3 }, p: 2, q: 3 }; go(&mut b) }
