// corpus.md §5.K.208 R-escape-origin-names-the-other-parameter ❌ R-Escape: `g` declares that it lends out of `p` and lends out of `q`, so its caller writes `q` under the borrow
// Found by breaking the self-hosted check: with a mutant of `borrowed` (handing.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Escape @7
//~ UNCHECKED outcome
struct P: forget { x: Int, y: Int }
fn g(p: &P, q: &P) -> &{p.x}
Int { &q.y }
fn main() -> Int { let p = P { x: 1, y: 2 }; let q = P { x: 1, y: 2 }; let r = g(&p, &q); q.x = 5; *r }
