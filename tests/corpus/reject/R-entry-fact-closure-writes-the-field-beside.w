// corpus.md §5.K.208 R-entry-fact-closure-writes-the-field-beside ❌ R-EntryFact: a closure writes `p.m`, and the fact is about `p.n`: a closure that writes through `p` ends each fact about it
// Found by breaking the self-hosted check: with a mutant of `forgets` (prove.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-EntryFact @8
//~ UNCHECKED outcome
fn need(x: Int) -> Int requires x < 10 { x }
struct S: forget { n: Int, m: Int }
fn f(p: &mut S, q: &mut S) -> Int {
    if p.n < 10 { let f = || -> Unit { p.m = 99; }; f(); need(p.n) } else { 0 }
}
fn main() -> Int { let a = S { n: 3, m: 4 }; let b = S { n: 5, m: 6 }; f(&mut a, &mut b) }
