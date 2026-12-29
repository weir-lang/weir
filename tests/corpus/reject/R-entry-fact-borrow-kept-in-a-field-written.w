// corpus.md §5.K.208 R-entry-fact-borrow-kept-in-a-field-written ❌ R-EntryFact: `h.s` reborrows `p` and is written, and the fact is about `p.n`
// Found by breaking the self-hosted check: with a mutant of `Facts::named` (fact.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn need(x: Int) -> Int requires x < 10 { x }
struct S: forget { n: Int, m: Int }
struct K: forget { s: &mut S, k: Int }
fn f(p: &mut S, q: &mut S) -> Int {
    if p.n < 10 { let h = K { s: &mut *p, k: 1 }; h.s.n = 99; need(p.n) } else { 0 }
}
fn main() -> Int { let a = S { n: 3, m: 4 }; let b = S { n: 5, m: 6 }; f(&mut a, &mut b) }
