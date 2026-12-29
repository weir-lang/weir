// corpus.md §5.K.208 R-entry-fact-of-state-the-clause-writes-beside ❌ R-EntryFact: a clause reads `self.p.n` in its test and writes `self.c`, and no fact names a place behind the state
// Found by breaking the self-hosted check: with a mutant of `read` (value.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-EntryFact @8
//~ UNCHECKED outcome
fn need(x: Int) -> Int requires x < 10 { x }
struct S: forget { n: Int, m: Int }
effect E { tail op go() -> Unit; }
handler Cp(mut p: &mut S, mut c: Int) for E { tail go() { if self.p.n < 10 { self.c = 99; let k = need(self.p.n); } else { () } } }
fn f(p: &mut S, q: &mut S) -> Int {
    let y = S { n: 1, m: 2 }; with e = Cp(&mut y, 1) { e.go() }; p.n
}
fn main() -> Int { let a = S { n: 3, m: 4 }; let b = S { n: 5, m: 6 }; f(&mut a, &mut b) }
