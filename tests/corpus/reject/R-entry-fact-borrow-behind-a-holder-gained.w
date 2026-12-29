// corpus.md §5.K.208 R-entry-fact-borrow-behind-a-holder-gained ❌ R-EntryFact: `h.s` is given a reborrow of `p` through `g`, and written through `h`
// Found by breaking the self-hosted check: with a mutant of `assign` (place.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn need(x: Int) -> Int requires x < 10 { x }
struct S: forget { n: Int, m: Int }
struct K: forget { s: &mut S, k: Int }
fn f(p: &mut S, q: &mut S) -> Int {
    let y = S { n: 1, m: 2 }; let h = K { s: &mut y, k: 1 }; let g = &mut h; if p.n < 10 { g.s = &mut *p; h.s.n = 99; need(p.n) } else { 0 }
}
fn main() -> Int { let a = S { n: 3, m: 4 }; let b = S { n: 5, m: 6 }; f(&mut a, &mut b) }
