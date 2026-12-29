// corpus.md §5.K.208 R-entry-fact-struct-that-was-handed-another ❌ R-EntryFact: a struct that borrows `y` is handed on and written through; the fact is about `p.n`
// Found by breaking the self-hosted check: with a mutant of `may_write` (hands.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-EntryFact @10
//~ UNCHECKED outcome
fn need(x: Int) -> Int requires x < 10 { x }
struct S: forget { n: Int, m: Int }
struct K: forget { s: &mut S, k: Int }
fn take(h: K) -> Unit { h.s.n = 99; }
fn f(p: &mut S, q: &mut S) -> Int {
    let y = S { n: 1, m: 2 }; if p.n < 10 { take(K { s: &mut y, k: 1 }); need(p.n) } else { 0 }
}
fn main() -> Int { let a = S { n: 3, m: 4 }; let b = S { n: 5, m: 6 }; f(&mut a, &mut b) }
