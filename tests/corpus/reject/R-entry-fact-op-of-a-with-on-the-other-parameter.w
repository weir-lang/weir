// corpus.md §5.K.208 R-entry-fact-op-of-a-with-on-the-other-parameter ❌ R-EntryFact: a `with` is opened on `q`, and the fact about `p.n` does not outlast it
// Found by breaking the self-hosted check: with a mutant of `exits` (prove.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-EntryFact @10
//~ UNCHECKED outcome
fn need(x: Int) -> Int requires x < 10 { x }
struct S: forget { n: Int, m: Int }
effect E { tail op go() -> Unit; }
handler W(mut p: &mut S) for E { tail go() { self.p.n = 99; } }
fn f(p: &mut S, q: &mut S) -> Int {
    if p.n < 10 { with e = W(&mut *q) { e.go() }; need(p.n) } else { 0 }
}
fn main() -> Int { let a = S { n: 3, m: 4 }; let b = S { n: 5, m: 6 }; f(&mut a, &mut b) }
