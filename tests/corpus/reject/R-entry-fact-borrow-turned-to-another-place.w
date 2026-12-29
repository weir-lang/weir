// corpus.md §5.K.208 R-entry-fact-borrow-turned-to-another-place ❌ R-EntryFact: `r.n < 10` was read before `r` was made to borrow another struct
// Found by breaking the self-hosted check: with a mutant of `written` (value.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-EntryFact @8
//~ UNCHECKED outcome
fn need(x: Int) -> Int requires x < 10 { x }
struct S: forget { n: Int, m: Int }
fn f(p: &mut S, q: &mut S) -> Int {
    let y = S { n: 1, m: 2 }; let r = &*p; if r.n < 10 { r = &y; need(r.n) } else { 0 }
}
fn main() -> Int { let a = S { n: 3, m: 4 }; let b = S { n: 5, m: 6 }; f(&mut a, &mut b) }
